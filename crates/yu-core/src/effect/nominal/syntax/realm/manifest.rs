//! Editable roots and the installed layout from §2.6.
use super::{Error, version};
use serde::Deserialize;
use std::{
    env, fs, io,
    path::{Component, Path, PathBuf},
};

pub(super) const MANIFEST: &str = "realm.toml";
pub(super) const LOCK: &str = "yulang.lock";
pub(super) const SNAPSHOT: &str = "snapshot.json";

pub(super) fn library(create: bool) -> Result<PathBuf, Error> {
    storage("realms/local", create)
}

pub(super) fn storage(relative: &str, create: bool) -> Result<PathBuf, Error> {
    storage_at(registry(), relative, create)
}

pub(super) fn registry() -> PathBuf {
    env::var_os("YUAMI_LIB_DIR")
        .or_else(|| env::var_os("YULANG_LIB_DIR"))
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            std::env::home_dir()
                .map(|d| {
                    let legacy = d.join(".yulang");
                    if legacy.is_dir() {
                        legacy
                    } else {
                        d.join(".yuami")
                    }
                })
                .unwrap_or_else(|| env::temp_dir().join("yulang"))
                .join("lib")
        })
}

pub(super) fn storage_at(root: PathBuf, relative: &str, create: bool) -> Result<PathBuf, Error> {
    if create {
        fs::create_dir_all(&root).map_err(|e| Error::io(&root, e))?;
    }
    let base = if root.try_exists().map_err(|e| Error::io(&root, e))? {
        root.canonicalize().map_err(|e| Error::io(&root, e))?
    } else {
        root
    };
    subdir(&base, Path::new(relative), create)
}

// Components below the user-selected root are managed by Yulang. In
// particular, an editable project cannot redirect .yulang/versions through
// a checked-in symlink. Read-only resolution never creates a directory.
pub(super) fn subdir(base: &Path, suffix: &Path, create: bool) -> Result<PathBuf, Error> {
    let mut path = base.to_path_buf();
    for component in suffix.components() {
        let Component::Normal(name) = component else {
            return Err(Error::Outside(suffix.into()));
        };
        path.push(name);
        if create {
            match fs::create_dir(&path) {
                Ok(()) => continue,
                Err(e) if e.kind() == io::ErrorKind::AlreadyExists => (),
                Err(e) => return Err(Error::io(&path, e)),
            }
        }
        match fs::symlink_metadata(&path) {
            Ok(metadata) if metadata.is_dir() => (),
            Ok(_) => return Err(Error::Outside(path)),
            Err(e) if !create && e.kind() == io::ErrorKind::NotFound => {
                return Ok(base.join(suffix));
            }
            Err(e) => return Err(Error::io(&path, e)),
        }
    }
    Ok(path)
}

pub(super) fn regular(path: &Path) -> Result<bool, Error> {
    match fs::symlink_metadata(path) {
        Ok(meta) if meta.is_file() => Ok(true),
        Ok(_) => Err(Error::Outside(path.into())),
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(false),
        Err(e) => Err(Error::io(path, e)),
    }
}

pub(super) fn editable(file: &Path) -> Result<PathBuf, Error> {
    let parent = file.parent().ok_or_else(|| Error::Outside(file.into()))?;
    for root in parent.ancestors() {
        let path = root.join(MANIFEST);
        if regular(&path)? {
            Manifest::read(&path)?;
            return Ok(root.to_owned());
        }
    }
    Ok(parent.to_owned())
}

pub(in super::super) fn segment(name: &str) -> bool {
    !name.is_empty()
        && !name.contains(['/', '\\', ':', '\0'])
        && matches!(
            Path::new(name).components().next(),
            Some(Component::Normal(_))
        )
}

#[derive(Deserialize)]
struct Manifest {
    realm: Realm,
    dependencies: Option<toml::Value>,
}

#[derive(Deserialize)]
pub(super) struct Realm {
    name: Option<String>,
    identity: Option<String>,
    version: Option<String>,
}

impl Manifest {
    fn read(path: &Path) -> Result<Realm, Error> {
        let data = fs::read_to_string(path).map_err(|e| Error::io(path, e))?;
        Self::parse(path, &data)
    }
    fn parse(path: &Path, data: &str) -> Result<Realm, Error> {
        let doc: Manifest =
            toml::from_str(data).map_err(|e| Error::invalid(path, e.to_string()))?;
        if doc.dependencies.is_some() {
            return Err(Error::invalid(
                path,
                "[dependencies] is not allowed. Declare dependencies with use in the source",
            ));
        }
        if ![&doc.realm.name, &doc.realm.identity]
            .iter()
            .any(|field| field.as_deref().is_some_and(|s| !s.trim().is_empty()))
        {
            return Err(Error::invalid(path, "missing realm.identity or realm.name"));
        }
        Ok(doc.realm)
    }
}

pub(super) fn check_frozen(
    path: &Path,
    bytes: &[u8],
    name: Option<&str>,
    identity: &str,
) -> Result<(), Error> {
    let text = std::str::from_utf8(bytes).map_err(|e| Error::invalid(path, e.to_string()))?;
    let manifest = Manifest::parse(path, text)?;
    if manifest
        .name
        .as_deref()
        .is_none_or(|n| !n.split('/').all(segment) || name.is_some_and(|expected| expected != n))
        || manifest.identity.as_deref() != Some(identity)
        || manifest.version.is_some()
    {
        return Err(Error::invalid(
            path,
            "snapshot manifest does not match its realm",
        ));
    }
    Ok(())
}

pub(super) struct Release {
    pub name: String,
    pub version: String,
    pub identity: String,
    pub frozen: Vec<u8>,
}

impl Release {
    pub fn read(root: &Path, requested: Option<&str>) -> Result<Self, Error> {
        let path = root.join(MANIFEST);
        if !regular(&path)? {
            return Err(Error::invalid(&path, "missing realm.toml"));
        }
        Self::from_manifest(&path, Manifest::read(&path)?, requested)
    }

    pub fn remote(bytes: &[u8], version: &str) -> Result<Self, Error> {
        let path = Path::new(MANIFEST);
        let text = std::str::from_utf8(bytes).map_err(|e| Error::invalid(path, e.to_string()))?;
        Self::from_manifest(path, Manifest::parse(path, text)?, Some(version))
    }

    fn from_manifest(path: &Path, manifest: Realm, requested: Option<&str>) -> Result<Self, Error> {
        let name = manifest.name.as_deref().unwrap_or_default().trim();
        if !name.split('/').all(segment) {
            return Err(Error::invalid(
                path,
                "expected a realm.name made of nonempty path segments",
            ));
        }
        let declared = manifest.version.as_deref().map(str::trim);
        let v = match (declared, requested) {
            (Some(d), Some(r)) if d != r => {
                return Err(Error::invalid(
                    path,
                    format!("realm.version {d} differs from requested version {r}"),
                ));
            }
            (Some(v), _) | (_, Some(v)) => v,
            (None, None) => {
                return Err(Error::invalid(
                    path,
                    "missing realm.version (realm install also accepts --version)",
                ));
            }
        };
        version::release(v)?;
        let identity = manifest
            .identity
            .as_deref()
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .map(str::to_owned)
            .unwrap_or_else(|| format!("local/{name}"));
        let quote = |s: &str| serde_json::to_string(s).expect("strings are serializable");
        let frozen = format!(
            "[realm]\nidentity = {}\nname = {}\n",
            quote(&identity),
            quote(name)
        )
        .into_bytes();
        Ok(Self {
            name: name.to_owned(),
            version: v.to_owned(),
            identity,
            frozen,
        })
    }
}
