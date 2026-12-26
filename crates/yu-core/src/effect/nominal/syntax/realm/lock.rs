//! One record per entry, including an empty record for an opted-in script.
//! The CLI publishes only a complete resolution from a successful operation.
use super::{
    Error, manifest,
    version::{self, Request},
};
use semver::Version;
use serde::{Deserialize, Serialize};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs::{self, File},
    io::Write,
    path::{Path, PathBuf},
    rc::Rc,
};

type Pins = BTreeMap<String, Pin>;

#[derive(Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Pin {
    name: String,
    version: String,
    sha256: String,
    bands: BTreeSet<String>,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Book {
    format: u32,
    entries: BTreeMap<String, Pins>,
}

// Index a version once, even if the source selects it under several
// ranges. Speculative cache replay borrows the whole read-only index.
struct Previous {
    pins: Pins,
    digests: BTreeMap<String, String>,
}

impl Previous {
    fn read(pins: Pins, path: &Path) -> Result<Rc<Self>, Error> {
        let mut digests = BTreeMap::new();
        for (request, pin) in &pins {
            let (name, qualifier) = request
                .split_once(' ')
                .map_or((request.as_str(), None), |(n, q)| (n, Some(q)));
            let valid_path = |s: &str| s.split('/').all(manifest::segment);
            if name.strip_prefix("local/") != Some(pin.name.as_str())
                || !valid_path(&pin.name)
                || !Request::parse(qualifier)?.matches(&version::release(&pin.version)?)
                || pin.bands.is_empty()
                || !pin.bands.iter().all(|band| valid_path(band))
                || pin.sha256.len() != 64
                || !pin.sha256.as_bytes().iter().all(u8::is_ascii_hexdigit)
            {
                return Err(Error::invalid(
                    path,
                    format!("inconsistent pin for {request}"),
                ));
            }
            let k = format!("{}@{}", pin.name, pin.version);
            if digests
                .insert(k, pin.sha256.clone())
                .is_some_and(|prior| prior != pin.sha256)
            {
                return Err(Error::changed(&pin.name, &pin.version));
            }
        }
        Ok(Rc::new(Self { pins, digests }))
    }
}

/// Prepared by the native CLI. The resolver adds requests as files are
/// reached. Consumers which only check a document never call save.
#[derive(Clone)]
pub struct Lock {
    pub(in super::super) root: PathBuf,
    entry: String,
    update: bool,
    before: Option<Rc<Previous>>,
    next: Pins,
}

impl Lock {
    pub fn open(file: &Path, update: bool) -> Result<Self, Error> {
        let absolute = std::path::absolute(file).map_err(|e| Error::io(file, e))?;
        let file = absolute.canonicalize().unwrap_or(absolute);
        let root = manifest::editable(&file)?;
        let entry = file
            .strip_prefix(&root)
            .ok()
            .and_then(Path::to_str)
            .ok_or_else(|| Error::Outside(file.clone()))?
            .replace(std::path::MAIN_SEPARATOR, "/");
        let path = root.join(manifest::LOCK);
        let before = Book::open(&path)?
            .entries
            .remove(&entry)
            .map(|pins| Previous::read(pins, &path))
            .transpose()?;
        Ok(Self {
            root,
            entry,
            update,
            before,
            next: Pins::new(),
        })
    }

    pub fn is_tracked(&self) -> bool {
        self.before.is_some()
    }

    pub fn path(&self) -> PathBuf {
        self.root.join(manifest::LOCK)
    }

    /// Merge unrelated successful runs. Two writers for the same entry
    /// may agree, but a stale writer must not undo a newer resolution.
    pub fn save(self, opt_in: bool) -> Result<(), Error> {
        let before = self.before.as_ref().map(|p| &p.pins);
        if before.is_none() && !opt_in || before == Some(&self.next) {
            return Ok(());
        }
        let path = self.path();
        let _guard = directory_lock(&self.root)?;
        let mut book = Book::open(&path)?;
        let current = book.entries.get(&self.entry);
        if current == Some(&self.next) {
            return Ok(());
        }
        if current != before {
            return Err(Error::Conflict(path));
        }
        book.entries.insert(self.entry, self.next);
        let mut tmp =
            tempfile::NamedTempFile::new_in(&self.root).map_err(|e| Error::io(&path, e))?;
        serde_json::to_writer_pretty(&mut tmp, &book)
            .map_err(|e| Error::invalid(&path, e.to_string()))?;
        tmp.write_all(b"\n")
            .and_then(|()| tmp.as_file().sync_all())
            .map_err(|e| Error::io(&path, e))?;
        tmp.persist(&path).map_err(|e| Error::io(&path, e.error))?;
        Ok(())
    }

    pub(super) fn prefix(&self, parts: &[String], qualifier: Option<&str>) -> Option<usize> {
        let pins = &self.before.as_ref()?.pins;
        (1..parts.len()).rev().find(|&end| {
            pins.get(&key(&parts[..end].join("/"), qualifier))
                .is_some_and(|pin| pin.bands.contains(&parts[end..].join("/")))
        })
    }

    pub(super) fn choose(
        &self,
        name: &str,
        qualifier: Option<&str>,
        available: &[Version],
    ) -> Result<Version, Error> {
        let key = key(name, qualifier);
        if let Some(pin) = self.next.get(&key) {
            return version::release(&pin.version);
        }
        let prior = self.before.as_ref().and_then(|p| p.pins.get(&key));
        if let Some(pin) = prior
            && !self.update
        {
            let fixed = version::release(&pin.version)?;
            if !available.contains(&fixed) {
                return Err(Error::MissingPin {
                    name: name.into(),
                    version: pin.version.clone(),
                });
            }
            return Ok(fixed);
        }
        let chosen =
            Request::parse(qualifier)?
                .best(available)
                .ok_or_else(|| Error::NoRelease {
                    name: name.into(),
                    requested: qualifier.map(String::from),
                })?;
        if let Some(pin) = prior
            && chosen < &version::release(&pin.version)?
        {
            return Err(Error::Downgrade {
                name: name.into(),
                pinned: pin.version.clone(),
                found: chosen.to_string(),
            });
        }
        Ok(chosen.clone())
    }

    pub(super) fn record(
        &mut self,
        name: &str,
        qualifier: Option<&str>,
        version: &str,
        digest: &str,
        band: String,
    ) -> Result<(), Error> {
        // Even a new source spelling can select a version already pinned
        // through a different range or a transitive dependency.
        if let Some(prior) = &self.before
            && let Some(old) = prior.digests.get(&format!("{name}@{version}"))
            && old != digest
        {
            return Err(Error::changed(name, version));
        }
        let pin = self
            .next
            .entry(key(name, qualifier))
            .or_insert_with(|| Pin {
                name: name.into(),
                version: version.into(),
                sha256: digest.into(),
                bands: BTreeSet::new(),
            });
        pin.bands.insert(band);
        Ok(())
    }
}

// An alias or a new line number does not change a version request.
// The same request in a shared child belongs to the current entry.
fn key(name: &str, qualifier: Option<&str>) -> String {
    match qualifier {
        Some(v) => format!("local/{name} {v}"),
        None => format!("local/{name}"),
    }
}

impl Book {
    fn open(path: &Path) -> Result<Self, Error> {
        if !manifest::regular(path)? {
            return Ok(Self {
                format: 1,
                entries: BTreeMap::new(),
            });
        }
        let file = fs::read(path).map_err(|e| Error::io(path, e))?;
        let book: Self =
            serde_json::from_slice(&file).map_err(|e| Error::invalid(path, e.to_string()))?;
        if book.format != 1 {
            return Err(Error::invalid(path, "unsupported yulang.lock format"));
        }
        Ok(book)
    }
}

// Lock a stable object, never the replaceable yulang.lock inode.
fn directory_lock(root: &Path) -> Result<File, Error> {
    #[cfg(unix)]
    let file = File::open(root).map_err(|e| Error::io(root, e))?;
    #[cfg(not(unix))]
    let file = {
        let dir = manifest::subdir(root, Path::new(".yulang"), true)?;
        let path = dir.join("write-lock");
        manifest::regular(&path)?;
        File::options()
            .create(true)
            .read(true)
            .write(true)
            .truncate(false)
            .open(&path)
            .map_err(|e| Error::io(&path, e))?
    };
    file.lock().map_err(|e| Error::io(root, e))?;
    Ok(file)
}
