//! §2.6. A band has a root scope of its own. The route identifies that
//! scope, not a spelling to insert among the reader's lexical children.
#[cfg(not(target_family = "wasm"))]
use super::super::realm;
use super::*;

#[derive(Clone, PartialEq, Eq)]
#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
pub(super) enum Route {
    Current(Vec<String>),
    Local(Vec<String>, Option<String>),
    Remote(String, String, Option<String>),
}

impl Route {
    #[cfg(not(target_family = "wasm"))]
    pub(super) fn valid(&self) -> bool {
        let parts = match self {
            Self::Current(parts) if !parts.is_empty() => parts,
            Self::Local(parts, _) if parts.len() >= 2 => parts,
            Self::Remote(library, band, _) => {
                return yu_syntax::remote_library(library).as_ref() == Some(library)
                    && realm::segment(band)
                    && !band.contains('.');
            }
            _ => return false,
        };
        parts.iter().all(|s| realm::segment(s))
    }
    // The lexer puts realm/ on UseTree and local/... on UsePath. Only the
    // part after the last slash-qualified segment is a module/member path.
    pub(super) fn parse(
        tree: &Node,
        path: &Node,
        names: &mut Vec<String>,
        version: Option<String>,
    ) -> Result<Option<Self>, Diagnostic> {
        let current = tokens(tree).any(|t| t.kind() == K::RealmKw);
        let mut count = 0;
        let mut slash = false;
        let mut ended = false;
        for t in tokens(path) {
            match t.kind() {
                K::Identifier if !ended => count += 1,
                K::Slash if ended => return Err(unsupported(path)),
                K::Slash => slash = true,
                K::ColonColon => ended = true,
                _ => {}
            }
        }
        // Existing author/title::chapter paths are lexical modules
        // (§Yumark). Dotted hosts, realm/ and local/ select another band.
        if !current && (!slash || !external(path)) {
            return if version.is_none() {
                Ok(None)
            } else {
                Err(unsupported(tree))
            };
        }
        if count == 0
            || tokens(tree).any(|t| {
                matches!(t.kind(), K::ModKw | K::BandKw) || (!current && t.kind() == K::Slash)
            })
        {
            return Err(unsupported(tree));
        }
        let mut prefix: Vec<_> = names.drain(..count).collect();
        if current && version.is_none() {
            Ok(Some(Self::Current(prefix)))
        } else if !current && prefix.len() >= 3 && prefix[0] == "local" {
            prefix.remove(0);
            Ok(Some(Self::Local(prefix, version)))
        } else if !current && prefix.len() >= 3 {
            let band = prefix.pop().unwrap();
            let library =
                yu_syntax::remote_library(&prefix.join("/")).ok_or_else(|| unsupported(path))?;
            Ok(Some(Self::Remote(library, band, version)))
        } else {
            Err(unsupported(tree))
        }
    }
}

fn external(path: &Node) -> bool {
    let mut path = tokens(path);
    path.next().is_some_and(|t| {
        t.kind() == K::Identifier && (t.text() == "local" || t.text().contains('.'))
    }) && path.next().is_some_and(|t| t.kind() == K::Slash)
}

pub(super) fn qualified(site: &Node) -> bool {
    site.kind() == K::UseDeclaration
        && site.first_child().is_some_and(|tree| {
            tokens(&tree).any(|t| t.kind() == K::RealmKw)
                || tree
                    .first_child()
                    .is_some_and(|p| p.kind() == K::UsePath && external(&p))
        })
}

#[derive(Default)]
pub(super) struct Bands<'a> {
    pub entry: Option<&'a Path>,
    pub roots: HashMap<PathBuf, usize>,
    pub members: HashSet<PathBuf>,
    pub watched: HashSet<PathBuf>,
    pub current: Option<Location>,
    #[cfg(not(target_family = "wasm"))]
    pub lock: Option<&'a mut realm::Lock>,
    #[cfg(not(target_family = "wasm"))]
    pub resolution: Option<Rc<Resolution>>,
}

// Header discovery and body linking must observe one catalogue and one
// set of immutable sources, even when an installation races the compiler.
#[cfg(not(target_family = "wasm"))]
#[derive(Clone, Default)]
pub(super) struct Resolution {
    reader: Option<realm::Lock>,
    library: realm::Library,
}

#[derive(Clone)]
pub(super) struct Location {
    pub root: PathBuf,
    pub files: Option<Rc<Sources>>,
    label: String,
    #[cfg(not(target_family = "wasm"))]
    pub digest: Option<String>,
}

impl Bands<'_> {
    pub(super) fn select(
        &mut self,
        route: Route,
        virtual_files: Option<&Sources>,
    ) -> Result<(Location, PathBuf), ModuleError> {
        if let Route::Remote(library, ..) = &route
            && (self.entry.is_none() || virtual_files.is_some() || cfg!(target_family = "wasm"))
        {
            return Err(ModuleError::RemoteNeedsFile(library.clone()));
        }
        let Some(file) = self.entry else {
            return Err(ModuleError::NoDirectory("band".into()));
        };
        if let Route::Current(parts) = &route
            && let Some(location) = &self.current
        {
            return Ok((location.clone(), band_path(parts)));
        }
        if let Some(files) = virtual_files {
            let Route::Current(parts) = route else {
                return Err(ModuleError::NoDirectory("local".into()));
            };
            let parent = file
                .parent()
                .ok_or_else(|| ModuleError::NoDirectory("realm".into()))?;
            let root = parent
                .ancestors()
                .find(|dir| files.contains_key(&dir.join("realm.toml")))
                .unwrap_or(parent);
            return Ok((
                Location {
                    root: root.into(),
                    files: None,
                    label: "realm".into(),
                    #[cfg(not(target_family = "wasm"))]
                    digest: None,
                },
                band_path(&parts),
            ));
        }
        #[cfg(target_family = "wasm")]
        return Err(ModuleError::NoDirectory("realm".into()));
        #[cfg(not(target_family = "wasm"))]
        {
            let resolution = Rc::make_mut(self.resolution.get_or_insert_with(Default::default));
            if self.lock.is_none() && resolution.reader.is_none() {
                resolution.reader =
                    Some(realm::Lock::open(file, false).map_err(ModuleError::Realm)?);
            }
            let lock = self
                .lock
                .as_deref_mut()
                .or(resolution.reader.as_mut())
                .unwrap();
            let resolved = match route {
                Route::Current(parts) => {
                    return Ok((
                        Location {
                            root: lock.root.clone(),
                            files: None,
                            label: "realm".into(),
                            digest: None,
                        },
                        band_path(&parts),
                    ));
                }
                Route::Local(parts, version) => {
                    resolution.library.resolve(lock, &parts, version.as_deref())
                }
                Route::Remote(library, band, version) => {
                    resolution
                        .library
                        .remote(lock, &library, &band, version.as_deref())
                }
            }
            .map_err(ModuleError::Realm)?;
            Ok((
                Location {
                    root: resolved.root,
                    files: Some(resolved.files),
                    label: resolved.label,
                    digest: Some(resolved.digest),
                },
                resolved.band,
            ))
        }
    }
}

fn band_path(parts: &[String]) -> PathBuf {
    parts.iter().collect::<PathBuf>().with_extension("yu")
}

impl Loader<'_> {
    pub(super) fn band(
        &mut self,
        owner: usize,
        route: Route,
        site: &Node,
    ) -> Result<usize, Diagnostic> {
        let fail = |e| error(site, Cause::ModuleLoad(Box::new(e)));
        let (location, band) = self
            .bands
            .select(route.clone(), self.sources)
            .map_err(fail)?;
        let file = location.root.join(&band);
        let sources = location.files.as_deref().or(self.sources);
        if self.sources.is_none()
            && let Some(parser) = &mut self.parsed
        {
            parser.disk_candidate(&file);
            #[cfg(not(target_family = "wasm"))]
            if let Some(reader) = self
                .bands
                .resolution
                .as_ref()
                .and_then(|r| r.reader.as_ref())
            {
                parser.disk_candidate(&reader.path());
            }
            if self.bands.watched.insert(location.root.clone()) {
                parser.disk_candidate(&location.root.join("realm.toml"));
                if let Some(files) = &location.files {
                    parser.disk_candidate(&location.root.join("snapshot.json"));
                    parser.disk_candidate(&location.root.join("yulang.lock"));
                    for path in files.keys() {
                        parser.disk_candidate(path);
                    }
                }
            }
        }
        if sources.is_some_and(|sources| !sources.contains_key(&file)) {
            return Err(fail(ModuleError::MissingBand(file)));
        }
        let path = files::identity(&file, sources).map_err(|e| {
            if e.kind() == std::io::ErrorKind::NotFound {
                fail(ModuleError::MissingBand(file.clone()))
            } else {
                fail(ModuleError::Io(file.clone(), e.kind()))
            }
        })?;
        let existing = self.bands.roots.get(&path).copied();
        #[cfg(not(target_family = "wasm"))]
        if self.sources.is_none() {
            self.link.searches.push(Search::band(
                self.link.source_id(site),
                route,
                &path,
                location.digest.clone(),
                existing.is_none(),
            ));
        }
        if let Some(target) = existing {
            if self.active.contains(&path) && self.link.scopes[owner].band != Some(target) {
                return Err(fail(ModuleError::Cycle(file)));
            }
            return Ok(target);
        }
        if self.bands.members.contains(&path) {
            return Err(fail(ModuleError::BandConflict(file)));
        }
        let label = format!(
            "{}/{}",
            location.label,
            band.with_extension("").to_string_lossy().replace('\\', "/")
        );
        let before = self.bands.current.replace(location);
        let target = self.link.scopes.len();
        self.bands.roots.insert(path.clone(), target);
        let loaded = self.read_file(None, file, path, site);
        self.bands.current = before;
        let scope = loaded?;
        debug_assert_eq!(scope, target);
        self.link.scopes[scope].band_name = Some(label);
        Ok(scope)
    }
}

impl Link {
    /// §2.2. Bundled programs have no band root. They form one band of
    /// their own, so their `our` names stay inside the standard library.
    pub(super) fn crosses_band(&self, from: usize, reader: usize) -> bool {
        self.scopes[from].band != self.scopes[reader].band
    }

    pub(super) fn band_namespace(
        &self,
        reader: usize,
        root: usize,
        names: &[String],
        site: &Node,
    ) -> Result<usize, Diagnostic> {
        let mut scope = root;
        let external = self.scopes[reader].band != Some(root);
        for name in names {
            let Some(&(child, exported)) = self.scopes[scope].children.get(name) else {
                return Err(error(site, Cause::Unknown(name.clone())));
            };
            if external && !self.scopes[child].external || !external && scope != root && !exported {
                return Err(error(site, Cause::Unknown(name.clone())));
            }
            scope = child;
        }
        Ok(scope)
    }
}
