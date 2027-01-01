//! A snapshot covers one complete installed realm. The bytes which pass
//! verification also supply the module loader, including nested mod files.
mod y2;

use super::{
    Error,
    manifest::{self, LOCK, MANIFEST, Release, SNAPSHOT},
    remote::Origin,
};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeMap,
    fs, io,
    path::{Path, PathBuf},
    sync::Arc,
};

pub(super) type Contents = BTreeMap<String, Vec<u8>>;

pub(super) struct Snapshot {
    files: Contents,
    pub digest: String,
    meta: Metadata,
    // Untrusted, transient build products. Never part of source resolution
    // or snapshot metadata. Consume only after verification and publication.
    pub(super) syntax: BTreeMap<String, String>,
}

#[derive(Serialize, Deserialize)]
struct Metadata {
    format_version: u32,
    identity: String,
    version: String,
    source_hash: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    origin: Option<Origin>,
}

#[derive(Deserialize)]
#[serde(untagged)]
enum Header {
    Current(Metadata),
    Legacy(y2::Legacy),
}

impl Snapshot {
    pub fn freeze(root: &Path, release: Release, library: &Path) -> Result<Self, Error> {
        let files = read_sources(root, Some(library), false)?;
        Ok(Self::assemble(files, release, None))
    }

    pub fn check_main(&self, root: &Path) -> Result<(), Error> {
        super::check::check_main(root, &self.files)
    }

    pub(super) fn remote(
        mut files: Contents,
        version: &str,
        origin: Origin,
    ) -> Result<Self, Error> {
        // The manifest is relative to the downloaded release. Report its
        // origin even if it was reached through several transitive imports.
        let release = super::remote::validate(&files)
            .and_then(|()| Release::remote(&files[MANIFEST], version))
            .map_err(|e| match e {
                Error::Invalid(path, detail) => {
                    let base = format!("{}@{version}", origin.library);
                    Error::Invalid(Path::new(&base).join(path), detail)
                }
                e => e,
            })?;
        files.remove(MANIFEST);
        Ok(Self::assemble(files, release, Some(origin)))
    }

    fn assemble(mut files: Contents, release: Release, origin: Option<Origin>) -> Self {
        files.insert(MANIFEST.into(), release.frozen);
        let digest = digest(&release.identity, &files);
        let meta = Metadata {
            format_version: 3,
            origin,
            identity: release.identity,
            version: release.version,
            source_hash: digest.clone(),
        };
        Self {
            files,
            meta,
            syntax: BTreeMap::new(),
            digest,
        }
    }

    pub(super) fn origin(&self) -> Option<&Origin> {
        self.meta.origin.as_ref()
    }

    pub fn read(root: &Path, name: &str, version: &str, remote: bool) -> Result<Self, Error> {
        let file = root.join(SNAPSHOT);
        let raw = read_file(&file)?;
        let header: Header =
            serde_json::from_slice(&raw).map_err(|e| Error::invalid(&file, e.to_string()))?;
        let mut files = read_sources(root, None, false)?;
        let path = root.join(MANIFEST);
        files.insert(MANIFEST.into(), read_file(&path)?);
        let meta = match header {
            Header::Current(meta) => {
                if meta.source_hash != digest(&meta.identity, &files) {
                    return Err(Error::changed(name, version));
                }
                meta
            }
            Header::Legacy(v2) => v2.verified(name, version, &files)?,
        };
        if meta.format_version != 3 || meta.version != version {
            return Err(Error::invalid(
                &file,
                format!("expected a snapshot for {name} {version}"),
            ));
        }
        if remote != meta.origin.is_some()
            || meta.origin.as_ref().is_some_and(|s| !s.valid_for(name))
        {
            return Err(Error::invalid(
                &file,
                "snapshot origin does not match the requested library",
            ));
        }
        if remote {
            super::remote::validate(&files)?;
        }
        manifest::check_frozen(
            &path,
            &files[MANIFEST],
            (!remote).then_some(name),
            &meta.identity,
        )?;
        Ok(Self {
            files,
            digest: meta.source_hash.clone(),
            syntax: BTreeMap::new(),
            meta,
        })
    }

    pub(super) fn prepare_syntax(&self) {
        let mut batch = super::super::script::cached_syntax::Batch::default();
        let site = self
            .meta
            .origin
            .as_ref()
            .is_some_and(|o| matches!(o.source, super::remote::Method::Static { .. }));
        for (path, bytes) in &self.files {
            if !path.ends_with(".yu") {
                continue;
            }
            let hint = self.syntax.get(path).map(String::as_str);
            if site && hint.is_none() {
                continue;
            }
            if let Ok(text) = std::str::from_utf8(bytes) {
                let _ = batch.install(text, hint);
            }
        }
    }

    pub fn sources(self, root: &Path) -> Result<super::super::modules::Sources, Error> {
        self.files
            .into_iter()
            .filter(|(path, _)| path.ends_with(".yu"))
            .map(|(path, bytes)| {
                let path = root.join(path);
                let text = String::from_utf8(bytes)
                    .map_err(|_| Error::invalid(&path, "source must be UTF-8"))?;
                Ok((path, Arc::from(text)))
            })
            .collect()
    }

    // Prepare the entire directory on the destination filesystem. Never
    // modify an existing version, including after a racing installation.
    pub fn publish(&self, root: &Path, name: &str) -> Result<(), Error> {
        let parent = root.parent().ok_or_else(|| Error::Outside(root.into()))?;
        let validate = || {
            manifest::subdir(parent, Path::new(&self.meta.version), false)?;
            let old = Self::read(root, name, &self.meta.version, self.meta.origin.is_some())?;
            if old.digest != self.digest || old.meta.origin != self.meta.origin {
                return Err(Error::changed(name, &self.meta.version));
            }
            Ok(())
        };
        if root.try_exists().map_err(|e| Error::io(root, e))? {
            return validate();
        }
        let tmp = tempfile::Builder::new()
            .prefix(".install-")
            .tempdir_in(parent)
            .map_err(|e| Error::io(parent, e))?;
        write_files(tmp.path(), &self.files, root)?;
        let meta = tmp.path().join(SNAPSHOT);
        let bytes = serde_json::to_vec_pretty(&self.meta)
            .map_err(|e| Error::invalid(&meta, e.to_string()))?;
        fs::write(&meta, bytes).map_err(|e| Error::io(&meta, e))?;
        // Read back the published representation before it becomes visible.
        // This also catches a filesystem which collapses two remote paths.
        if self.meta.origin.is_some() {
            let checked = Self::read(tmp.path(), name, &self.meta.version, true)?;
            if checked.digest != self.digest {
                return Err(Error::changed(name, &self.meta.version));
            }
        }
        match fs::rename(tmp.path(), root) {
            Ok(()) => {
                let _ = tmp.keep();
                Ok(())
            }
            Err(_) if root.is_dir() => validate(),
            Err(e) => Err(Error::io(root, e)),
        }
    }
}

pub(super) fn write_files(stage: &Path, files: &Contents, root: &Path) -> Result<(), Error> {
    use std::io::Write;
    for (relative, bytes) in files {
        let dest = stage.join(relative);
        fs::create_dir_all(dest.parent().unwrap())
            .and_then(|()| fs::File::create_new(&dest))
            .and_then(|mut f| f.write_all(bytes))
            .map_err(|e| Error::io(&root.join(relative), e))?;
    }
    Ok(())
}

fn read_file(path: &Path) -> Result<Vec<u8>, Error> {
    if !manifest::regular(path)? {
        return Err(Error::io(path, io::ErrorKind::NotFound.into()));
    }
    fs::read(path).map_err(|e| Error::io(path, e))
}

pub(super) fn read_sources(
    root: &Path,
    registry: Option<&Path>,
    distributing: bool,
) -> Result<Contents, Error> {
    let mut files = Contents::new();
    let mut dirs = vec![PathBuf::new()];
    while let Some(sub) = dirs.pop() {
        let dir = root.join(&sub);
        let entries = fs::read_dir(&dir).map_err(|e| Error::io(&dir, e))?;
        for entry in entries {
            let entry = entry.map_err(|e| Error::io(&dir, e))?;
            let name = entry.file_name();
            // A project-local YULANG_LIB_DIR must not recursively include
            // its previously installed snapshots in the next release.
            if name == "target"
                || name == ".yulang"
                || (distributing && name == ".git")
                || registry.is_some_and(|r| r == entry.path())
            {
                continue;
            }
            let kind = entry.file_type().map_err(|e| Error::io(&entry.path(), e))?;
            let relative = sub.join(&name);
            let source = relative.extension().is_some_and(|e| e == "yu");
            if kind.is_symlink() && source {
                return Err(Error::Outside(entry.path()));
            }
            if !kind.is_dir() && !(kind.is_file() && source) {
                continue;
            }
            if !name.to_str().is_some_and(manifest::segment) {
                return Err(Error::Outside(entry.path()));
            }
            if kind.is_dir() {
                dirs.push(relative);
            } else {
                let key = relative.to_str().unwrap().replace('\\', "/");
                files.insert(key, read_file(&entry.path())?);
            }
        }
    }
    let lock = root.join(LOCK);
    if manifest::regular(&lock)? {
        files.insert(LOCK.into(), read_file(&lock)?);
    }
    Ok(files)
}

// Length framing separates file names and contents, including empty files.
fn digest(identity: &str, files: &Contents) -> String {
    let mut h = Sha256::new();
    h.update(b"Yulang realm v3\0");
    let mut field = |bytes: &[u8]| {
        h.update((bytes.len() as u64).to_le_bytes());
        h.update(bytes);
    };
    field(identity.as_bytes());
    for (path, data) in files {
        field(path.as_bytes());
        field(data);
    }
    format!("{:x}", h.finalize())
}
