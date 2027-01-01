//! §2.6. Native local installations. A library is scoped to a compilation:
//! a repeated import observes the same verified snapshot and version list.
mod check;
mod error;
mod lock;
mod manifest;
pub(super) use manifest::segment;
mod remote;
mod snapshot;
pub use remote::pack;
mod version;

use super::modules::Sources;
pub use error::Error;
use lock::LibraryName;
pub use lock::Lock;
use manifest::{Release, SNAPSHOT};
use semver::Version;
use snapshot::Snapshot;
use std::{
    collections::HashMap,
    fs, io,
    path::{Path, PathBuf},
    rc::Rc,
};

/// Freeze and publish an editable realm. Both destinations are immutable.
pub fn install(path: &Path, version: Option<&str>) -> Result<PathBuf, Error> {
    let path = path.canonicalize().map_err(|e| Error::io(path, e))?;
    let release = Release::read(&path, version)?;
    let name = release.name.clone();
    let version = release.version.clone();
    let library = manifest::library(true)?;
    let mut dest = library.clone();
    for part in name.split('/') {
        dest = manifest::subdir(&dest, Path::new(part), true)?;
        // A name may contain several segments. None of its ancestors
        // can be a release: adding a child would mutate a frozen snapshot.
        if manifest::regular(&dest.join(SNAPSHOT))? {
            return Err(Error::invalid(
                &dest,
                "cannot install inside a published snapshot",
            ));
        }
    }
    let dest = dest.join(&version);
    let frozen = manifest::subdir(&path, Path::new(".yulang/versions"), true)?.join(&version);
    let snapshot = Snapshot::freeze(&path, release, &library)?;
    snapshot.check_main(&path)?;
    snapshot.publish(&frozen, &name)?;
    snapshot.publish(&dest, &name)?;
    snapshot.prepare_syntax();
    Ok(dest)
}

#[derive(Clone, Default)]
pub(super) struct Library {
    base: Option<PathBuf>,
    remote: remote::Store,
    available: HashMap<String, Vec<Version>>,
    loaded: HashMap<PathBuf, (String, Rc<Sources>)>,
}

pub(super) struct Selection {
    pub root: PathBuf,
    pub band: PathBuf,
    pub files: Rc<Sources>,
    pub label: String,
    pub digest: String,
}

impl Library {
    pub fn resolve(
        &mut self,
        lock: &mut Lock,
        parts: &[String],
        qualifier: Option<&str>,
    ) -> Result<Selection, Error> {
        if self.base.is_none() {
            self.base = Some(manifest::library(false)?);
        }
        let library = self.base.as_ref().unwrap();
        // Keep the realm/band boundary of a locked request even when
        // another installed name is a longer or shorter prefix.
        let fixed = lock.prefix(parts, qualifier);
        for length in (1..parts.len()).rev() {
            if fixed.is_some_and(|len| len != length) {
                continue;
            }
            let name = parts[..length].join("/");
            let dir = library.join(&name);
            let versions = match self.available.entry(name.clone()) {
                std::collections::hash_map::Entry::Occupied(old) => old.into_mut(),
                std::collections::hash_map::Entry::Vacant(slot) => {
                    manifest::subdir(library, Path::new(&name), false)?;
                    slot.insert(catalogue(&dir)?)
                }
            };
            if versions.is_empty() && fixed.is_none() {
                continue;
            }
            let version = lock
                .choose(LibraryName::Local(&name), qualifier, versions)?
                .to_string();
            let root = dir.join(&version);
            let (digest, files) = match self.loaded.entry(root.clone()) {
                std::collections::hash_map::Entry::Occupied(old) => old.into_mut(),
                std::collections::hash_map::Entry::Vacant(slot) => {
                    let snapshot = Snapshot::read(&root, &name, &version, false)?;
                    slot.insert((snapshot.digest.clone(), Rc::new(snapshot.sources(&root)?)))
                }
            };
            lock.record(
                LibraryName::Local(&name),
                qualifier,
                &version,
                digest,
                None,
                parts[length..].join("/"),
            )?;
            let band = parts[length..]
                .iter()
                .collect::<PathBuf>()
                .with_extension("yu");
            return Ok(Selection {
                band,
                root,
                files: files.clone(),
                label: format!("local/{name}@{version}"),
                digest: digest.clone(),
            });
        }
        Err(Error::NoRelease {
            name: parts[..parts.len() - 1].join("/"),
            requested: qualifier.map(String::from),
        })
    }
}

fn catalogue(dir: &Path) -> Result<Vec<Version>, Error> {
    let mut versions = Vec::new();
    let entries = match fs::read_dir(dir) {
        Ok(entries) => entries,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(versions),
        Err(e) => return Err(Error::io(dir, e)),
    };
    for entry in entries {
        let entry = entry.map_err(|e| Error::io(dir, e))?;
        if let Some(raw) = entry.file_name().to_str()
            && let Ok(v) = version::release(raw)
            && entry
                .file_type()
                .map_err(|e| Error::io(&entry.path(), e))?
                .is_dir()
            && manifest::regular(&entry.path().join(SNAPSHOT))?
        {
            versions.push(v);
        }
    }
    Ok(versions)
}
