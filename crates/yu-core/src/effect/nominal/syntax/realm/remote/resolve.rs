//! Select a release before opening a band. An installed snapshot and a
//! freshly downloaded one cross the same lock and content checks.
use super::{
    super::{
        Error, Library, LibraryName, Lock, Selection, catalogue,
        lock::Access,
        manifest,
        snapshot::Snapshot,
        version::{self, Request},
    },
    BUNDLE_LIMIT, INDEX_LIMIT, Method, Origin, git, github,
    https::Client,
    site,
};
use crate::effect::nominal::syntax::modules::Sources;
use semver::Version;
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, HashMap},
    path::Path,
    rc::Rc,
};

/// A single command sees the same registry and networking policy. Build
/// the TLS connector lazily, so cache hits and offline checks never need it.
#[derive(Clone)]
pub(in super::super) struct Session {
    registry: std::path::PathBuf,
    agent: std::cell::OnceCell<ureq::Agent>,
}

impl Session {
    fn storage(&self, create: bool) -> Result<std::path::PathBuf, Error> {
        manifest::storage_at(self.registry.clone(), "realms/remote", create)
    }
    fn client<'a>(&self, library: &'a str) -> Result<Client<'a>, Error> {
        let agent = self.agent.get_or_init(|| {
            Client::transport(
                std::env::var_os("YUAMI_PRIVATE_HOSTS")
                    .or_else(|| std::env::var_os("YULANG_PRIVATE_HOSTS"))
                    .and_then(|value| value.into_string().ok())
                    .unwrap_or_default(),
                ureq::tls::TlsConfig::default(),
            )
        });
        Client::new(library, agent.clone())
    }
}

#[derive(Clone, Default)]
pub(in super::super) struct Store(HashMap<String, Shelf>);

#[derive(Clone)]
struct Shelf {
    installed: Vec<Version>,
    index: Option<Rc<Index>>,
    loaded: HashMap<Version, Loaded>,
}

#[derive(Clone)]
struct Loaded {
    files: Rc<Sources>,
    digest: String,
    source: Method,
}

impl Library {
    pub(in super::super::super) fn remote(
        &mut self,
        lock: &mut Lock,
        library: &str,
        band: &str,
        qualifier: Option<&str>,
    ) -> Result<Selection, Error> {
        // Validate the spelling before looking in the cache or contacting a server.
        Request::parse(qualifier).map_err(|e| super::version_error(Path::new(library), e))?;
        let session = lock.downloads.get_or_init(|| Session {
            registry: manifest::registry(),
            agent: Default::default(),
        });
        let id = format!("{:x}", Sha256::digest(library.as_bytes()));
        let dir = manifest::subdir(&session.storage(false)?, Path::new(&id), false)?;
        let shelf = match self.remote.0.entry(library.to_owned()) {
            std::collections::hash_map::Entry::Occupied(slot) => slot.into_mut(),
            std::collections::hash_map::Entry::Vacant(slot) => slot.insert(Shelf {
                installed: catalogue(&dir)?,
                index: None,
                loaded: HashMap::new(),
            }),
        };
        let (selected, expected) = shelf.resolve(lock, session, library, qualifier)?;
        let version = selected.to_string();
        let mut root = dir.join(&version);
        if !shelf.loaded.contains_key(&selected) {
            let snapshot = if shelf.installed.contains(&selected) {
                Snapshot::read(&root, library, &version, true)?
            } else {
                // The version must be approved by an index or by a previous
                // pin. Do not create any cache files before verification.
                let source = expected
                    .as_ref()
                    .ok_or_else(|| Error::Unavailable(library.into()))?;
                let snapshot = shelf
                    .download(&session.client(library)?, library, &version, source)
                    .map_err(|e| {
                        if !matches!(e, Error::Changed { .. })
                            && lock.access == Access::Missing
                            && lock.pinned_source(library, qualifier).is_some()
                        {
                            Error::Restore {
                                name: library.into(),
                                version: version.clone(),
                                cause: Box::new(e),
                            }
                        } else {
                            e
                        }
                    })?;
                lock.verify(
                    LibraryName::Remote(library),
                    &version,
                    &snapshot.digest,
                    Some(source),
                )?;
                let dest = manifest::subdir(&session.storage(true)?, Path::new(&id), true)?;
                // A missing registry could not be canonicalized during
                // discovery. Key the sources by the actual installation
                // path so the next band sees exactly the same files.
                root = dest.join(&version);
                snapshot.publish(&root, library)?;
                snapshot.prepare_syntax();
                shelf.installed.push(selected.clone());
                snapshot
            };
            let loaded = Loaded {
                source: snapshot
                    .origin()
                    .expect("verified remote origin")
                    .source
                    .clone(),
                digest: snapshot.digest.clone(),
                files: Rc::new(snapshot.sources(&root)?),
            };
            shelf.loaded.insert(selected.clone(), loaded);
        }
        let loaded = &shelf.loaded[&selected];
        if expected
            .as_ref()
            .is_some_and(|source| source != &loaded.source)
        {
            return Err(Error::changed(library, &version));
        }
        lock.record(
            LibraryName::Remote(library),
            qualifier,
            &version,
            &loaded.digest,
            Some(&loaded.source),
            band.to_owned(),
        )?;
        Ok(Selection {
            root,
            band: Path::new(band).with_extension("yu"),
            files: loaded.files.clone(),
            label: format!("{library}@{version}"),
            digest: loaded.digest.clone(),
        })
    }
}

impl Shelf {
    fn resolve(
        &mut self,
        lock: &Lock,
        session: &Session,
        library: &str,
        qualifier: Option<&str>,
    ) -> Result<(Version, Option<Method>), Error> {
        let address = LibraryName::Remote(library);
        let fixed = lock.pinned_source(library, qualifier);
        let label = || match qualifier {
            Some(q) => format!("{library} {q}"),
            None => library.into(),
        };
        if lock.access != Access::Refresh {
            // An offline update can move to a newer installed release even
            // when the previous pin is absent. A normal run must restore it.
            match lock.choose(address, qualifier, &self.installed) {
                Ok(v) => return Ok((v, None)),
                Err(Error::MissingPin { version, .. }) => {
                    if lock.access == Access::Missing
                        && let Some((v, method)) = fixed
                    {
                        return Ok((version::release(v)?, Some(method.clone())));
                    }
                    return Err(Error::Unavailable(format!(
                        "{library} {version} (yulang.lock)"
                    )));
                }
                Err(Error::NoRelease { .. }) if lock.access == Access::Offline => {
                    return Err(Error::Unavailable(label()));
                }
                Err(Error::NoRelease { .. }) => (),
                Err(e) => return Err(e),
            }
        }
        if self.index.is_none() {
            let index = Index::discover(&session.client(library)?, library, fixed.map(|(_, s)| s))?;
            if lock.access == Access::Refresh {
                lock.verify_advertised(library, &index.entries)?;
            }
            self.index = Some(Rc::new(index));
        }
        let index = self.index.as_ref().unwrap();
        let chosen = lock
            .choose(address, qualifier, &index.versions)
            .map_err(|e| match e {
                Error::NoRelease { .. } => Error::invalid(
                    Path::new(&label()),
                    "no matching remote release at the registry",
                ),
                _ => e,
            })?;
        Ok((chosen.clone(), index.entries.get(&chosen).cloned()))
    }

    fn download(
        &self,
        http: &Client,
        library: &str,
        version: &str,
        method: &Method,
    ) -> Result<Snapshot, Error> {
        match method {
            Method::Static { sha256 } => {
                let data = http.required(&format!("/{version}.json"), None, BUNDLE_LIMIT)?;
                site::decode(library, version, &data, sha256)
            }
            Method::Git { commit } => {
                let advertised = self.index.as_deref().and_then(|i| i.git.as_ref());
                let files = git::download(http, library, advertised, commit)?;
                Snapshot::remote(
                    files,
                    version,
                    Origin {
                        library: library.into(),
                        source: method.clone(),
                    },
                )
            }
        }
    }
}

struct Index {
    versions: Vec<Version>,
    entries: BTreeMap<Version, Method>,
    git: Option<git::Advertisement>,
}

impl Index {
    fn new(entries: BTreeMap<Version, Method>, git: Option<git::Advertisement>) -> Self {
        Self {
            versions: entries.keys().cloned().collect(),
            entries,
            git,
        }
    }

    fn discover(http: &Client, library: &str, pinned: Option<&Method>) -> Result<Self, Error> {
        if !github(library) && !matches!(pinned, Some(Method::Git { .. })) {
            let path = format!("/{}", site::INDEX);
            if let Some(data) = http.request(&path, None, INDEX_LIMIT)? {
                let entries = site::catalogue(&Path::new(library).join(site::INDEX), &data)?
                    .into_iter()
                    .map(|(v, sha256)| (v, Method::Static { sha256 }))
                    .collect();
                return Ok(Self::new(entries, None));
            }
            if pinned.is_some() {
                return Err(Error::invalid(
                    Path::new(library),
                    "HTTP 404 for pinned static version index",
                ));
            }
        }
        let git = git::discover(http, library, None)?;
        Ok(Self::new(git.entries(), Some(git)))
    }
}

#[cfg(test)]
mod tests;
