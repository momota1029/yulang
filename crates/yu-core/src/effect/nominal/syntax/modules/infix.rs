//! File-local operator environments. Only module declarations and use trees
//! participate in discovery. Do not accept or report provisional body syntax.
use super::{
    imports::{Request, alias_name, exclusions, named_imports},
    *,
};
use crate::effect::nominal::syntax::{SourceFile, surface, syntax_error, validate};
use std::{
    hash::{DefaultHasher, Hash, Hasher},
    sync::Arc,
};
use yu_syntax::{
    HeaderInfo, HeaderOperator, OperatorFixity, ParsedFile, SourceRevision,
    SyntaxDependencyProvenance, SyntaxEnvironmentKey, Visibility, parse_file, scan_header,
};

pub(in super::super) type Prepared = (ParsedFile, Infixes);

#[derive(Clone)]
pub(super) struct Child {
    pub(super) source: Arc<str>,
    // A borrowed power may itself come from a dependency. Reuse the exact
    // syntax and child revisions that supplied it when linking this file.
    pub(super) prepared: Option<Rc<Prepared>>,
}

#[derive(Clone, Default)]
pub(in super::super) struct Infixes {
    pub(super) names: HashMap<String, HeaderOperator>,
    // Link the very same bytes that supplied the selected operators.
    pub(super) children: HashMap<PathBuf, Child>,
    #[cfg(not(target_family = "wasm"))]
    pub(super) resolution: Option<Rc<bands::Resolution>>,
}

impl Infixes {
    pub(in super::super) fn has_imports(&self) -> bool {
        !self.children.is_empty()
    }

    pub(in super::super) fn active(&self) -> bool {
        !self.names.is_empty()
    }
}

/// A child must use the original entry's lock, even for imports in its
/// own header. Delay parsing until after the editor checks for reuse.
pub(in super::super) struct ChildInput<'a, 'b> {
    pub(super) prepared: Option<Prepared>,
    pub(super) bands: &'a mut bands::Bands<'b>,
}

impl ChildInput<'_, '_> {
    pub(in super::super) fn parse(
        self,
        lib: &Prelude,
        file: &super::super::SourceFile,
        sources: Option<&Sources>,
        mut observe: impl FnMut(&Path),
    ) -> Result<Prepared, Diagnostic> {
        if let Some(parsed) = self.prepared {
            return Ok(parsed);
        }
        let source = file.0.1.clone();
        Discovery {
            lib,
            sources,
            bands: self.bands,
            disk_candidate: &mut observe,
            active: HashSet::new(),
        }
        .parse(source.clone(), Arc::new(scan_header(source)), Some(file))
    }
    pub(in super::super) fn surface(
        self,
        lib: &Prelude,
        file: &super::super::SourceFile,
        sources: Option<&Sources>,
    ) -> Result<surface::Surface, Diagnostic> {
        #[cfg(not(target_family = "wasm"))]
        if self.prepared.is_none()
            && sources.is_none()
            && self
                .bands
                .current
                .as_ref()
                .is_some_and(|l| l.digest.is_some())
            && let Some(tree) = super::super::script::cached_syntax::load(lib, file.text())
        {
            let text = file.0.1.clone();
            let header = Arc::new(scan_header(text.clone()));
            let (syntax, infixes) = Discovery {
                lib,
                sources,
                bands: self.bands,
                disk_candidate: &mut |_| {},
                active: HashSet::new(),
            }
            .imports(&tree, &header, Some(file))?;
            // A selected operator changes the parse. Keep the exact child
            // revisions from this discovery and parse the body in that table.
            if !Arc::ptr_eq(&syntax, &lib.syntax) {
                return Prelude::prepared_surface((parse_file(text, header, syntax), infixes));
            }
            let mut result = surface::project_root(&tree, &text)?;
            result.sites.infixes = infixes;
            super::super::binders::exports(&result.root)?;
            return Ok(result);
        }
        Prelude::prepared_surface(self.parse(lib, file, sources, |_| {})?)
    }
}

impl Prelude {
    pub(in super::super) fn surface_at(
        &self,
        text: Arc<str>,
        path: Option<&Path>,
        sources: Option<&Sources>,
    ) -> Result<surface::Surface, Diagnostic> {
        let prepared = self.script_syntax(text, path, sources, |_| {})?;
        Self::prepared_surface(prepared)
    }

    pub(in super::super) fn prepared_surface(
        prepared: Prepared,
    ) -> Result<surface::Surface, Diagnostic> {
        Self::prepared_indexed(prepared, false).map(|(surface, _)| surface)
    }

    pub(in super::super) fn prepared_indexed(
        (parsed, infixes): Prepared,
        collect: bool,
    ) -> Result<(surface::Surface, Option<surface::lexical::Index>), Diagnostic> {
        validate(&parsed)?;
        let (surface, index) = if collect
            && parsed.header().operators().is_empty()
            && !infixes.active()
            && !infixes.has_imports()
        {
            let (mut result, index) = surface::project_indexed(&parsed)?;
            result.sites.infixes = infixes;
            let index = index.filter(|_| surface::lexical::eligible(&result));
            (result, index)
        } else {
            (project(&parsed, infixes)?, None)
        };
        super::super::binders::exports(&surface.root)?;
        Ok((surface, index))
    }

    pub(in super::super) fn script_syntax(
        &self,
        text: Arc<str>,
        path: Option<&Path>,
        sources: Option<&Sources>,
        disk_candidate: impl FnMut(&Path),
    ) -> Result<Prepared, Diagnostic> {
        self.entry_syntax(
            text,
            path,
            sources,
            disk_candidate,
            #[cfg(not(target_family = "wasm"))]
            None,
        )
    }

    pub(in super::super) fn surface_for_lock(
        &self,
        text: Arc<str>,
        path: Option<&Path>,
        #[cfg(not(target_family = "wasm"))] lock: Option<&mut super::super::realm::Lock>,
    ) -> Result<surface::Surface, Diagnostic> {
        Self::prepared_surface(self.entry_syntax(
            text,
            path,
            None,
            |_| {},
            #[cfg(not(target_family = "wasm"))]
            lock,
        )?)
    }

    fn entry_syntax(
        &self,
        text: Arc<str>,
        path: Option<&Path>,
        sources: Option<&Sources>,
        mut disk_candidate: impl FnMut(&Path),
        #[cfg(not(target_family = "wasm"))] lock: Option<&mut super::super::realm::Lock>,
    ) -> Result<Prepared, Diagnostic> {
        let mut bands = bands::Bands {
            entry: path,
            #[cfg(not(target_family = "wasm"))]
            lock,
            ..Default::default()
        };
        let (parsed, infixes) = Discovery {
            lib: self,
            sources,
            bands: &mut bands,
            disk_candidate: &mut disk_candidate,
            active: HashSet::new(),
        }
        .parse(text.clone(), Arc::new(scan_header(text)), path)?;
        #[cfg(not(target_family = "wasm"))]
        let infixes = Infixes {
            resolution: bands.resolution,
            ..infixes
        };
        Ok((parsed, infixes))
    }
}

struct Discovery<'a, 'b> {
    bands: &'a mut bands::Bands<'b>,
    lib: &'a Prelude,
    sources: Option<&'a Sources>,
    disk_candidate: &'a mut dyn FnMut(&Path),
    active: HashSet<PathBuf>,
}

impl Discovery<'_, '_> {
    fn parse(
        &mut self,
        text: Arc<str>,
        header: Arc<HeaderInfo>,
        path: Option<&Path>,
    ) -> Result<Prepared, Diagnostic> {
        let mut file = parse_file(text.clone(), header.clone(), self.lib.syntax.clone());
        let (syntax, mut infixes) = self.imports(file.green(), &header, path)?;
        if !Arc::ptr_eq(&syntax, &self.lib.syntax) {
            file = parse_file(text, header, syntax);
        }
        for op in file
            .resolved_operators()
            .iter()
            .filter(|o| o.fixity() == OperatorFixity::Infix)
        {
            infixes.names.insert(op.name().to_owned(), op.clone());
        }
        Ok((file, infixes))
    }

    fn imports(
        &mut self,
        tree: &rowan::GreenNode,
        header: &HeaderInfo,
        path: Option<&Path>,
    ) -> Result<(Arc<yu_syntax::SyntaxEnvironment>, Infixes), Diagnostic> {
        let mut syntax = self.lib.syntax.clone();
        let mut infixes = Infixes::default();
        if let Some(dir) = path.and_then(|p| Directories::for_file(p, 0)) {
            let root = Node::new_root(tree.clone());
            let requests = requests(&root)?;
            // One syntax entry per spelling. Prefer explicit names and leave
            // duplicate declarations or ambiguous glob reads to the linker.
            let explicit: HashSet<_> = requests
                .iter()
                .flat_map(|(_, selection)| selection.names.iter().map(|(_, alias)| alias.clone()))
                .chain(header.operators().iter().map(|op| op.name().to_owned()))
                .collect();
            for (name, selection) in requests {
                let failure = |reason| error(&selection.site, Cause::ModuleLoad(Box::new(reason)));
                // Unrelated loads stay in linker order. A missing source of
                // binding powers would otherwise be reported as a bad 'like'.
                let (file, source, location) = match self.load(&dir, &name) {
                    Ok(child) => child,
                    Err(reason) => {
                        if matches!(name, Target::Band(_))
                            || matches!(reason, ModuleError::Cycle(_))
                            || header
                                .operators()
                                .iter()
                                .filter_map(|op| op.binding_power().like())
                                .any(|(name, _)| selection.imports(name, &explicit))
                        {
                            return Err(failure(reason));
                        }
                        continue;
                    }
                };
                let dependency = Arc::new(scan_header(source.clone()));
                let exported = |op: &&HeaderOperator| {
                    op.visibility() != Visibility::Private
                        && (!matches!(name, Target::Band(_))
                            || op.visibility() == Visibility::Public)
                        && op.fixity() == OperatorFixity::Infix
                };
                // Resolve before aliasing. The defining file can see private
                // declarations and its own imports, the consumer cannot.
                let prepared = if dependency.operators().iter().filter(exported).any(|op| {
                    op.binding_power().like().is_some()
                        && !selection.spellings(op.name(), &explicit).is_empty()
                }) {
                    Some(Rc::new(self.prepare_child(
                        path,
                        &file,
                        source.clone(),
                        dependency.clone(),
                        &selection.site,
                        location,
                    )?))
                } else {
                    None
                };
                let child = infixes.children.entry(file.clone()).or_insert(Child {
                    source: source.clone(),
                    prepared,
                });
                let operators = match &child.prepared {
                    Some(child) => child.0.resolved_operators(),
                    None => dependency.operators(),
                };
                let mut selected = Vec::new();
                for op in operators.iter().filter(exported) {
                    for alias in selection.spellings(op.name(), &explicit) {
                        if infixes.names.contains_key(&alias) {
                            // A 'like' target is a syntax use, so the value
                            // linker will never see this ambiguous read.
                            if let Some((_, range)) = header
                                .operators()
                                .iter()
                                .filter_map(|op| op.binding_power().like())
                                .find(|(name, _)| *name == alias)
                            {
                                return Err(Diagnostic {
                                    cause: Cause::Ambiguous(alias),
                                    ..syntax_error(range.clone())
                                });
                            }
                        } else {
                            infixes.names.insert(alias.clone(), op.clone());
                            selected.push((op, alias));
                        }
                    }
                }
                if selected.is_empty() {
                    continue;
                }
                let mut h = DefaultHasher::new();
                source.hash(&mut h);
                let revision = SourceRevision::from_fingerprint(h.finish());
                file.hash(&mut h);
                syntax.key().hash(&mut h);
                for (op, alias) in &selected {
                    op.name().hash(&mut h);
                    let powers = op.binding_power();
                    for power in [powers.left(), powers.right()] {
                        power.map(yu_syntax::BindingPower::components).hash(&mut h);
                    }
                    alias.hash(&mut h);
                }
                let key = SyntaxEnvironmentKey::from_fingerprint(h.finish());
                let provenance = SyntaxDependencyProvenance::new(
                    file.to_string_lossy().into_owned().into(),
                    revision,
                );
                syntax = Arc::new(
                    syntax
                        .with_imported_infixes(
                            key,
                            provenance,
                            selected.iter().map(|(op, name)| (*op, name.as_str())),
                        )
                        .map_err(|e| match e {
                            yu_syntax::SyntaxEnvironmentBuildError::ConflictingImportedFixity {
                                spelling,
                                ..
                            } => error(&selection.site, Cause::Ambiguous(spelling.into())),
                            _ => unsupported(&selection.site),
                        })?,
                );
            }
        }
        Ok((syntax, infixes))
    }

    fn files(&self) -> Option<&Sources> {
        self.bands
            .current
            .as_ref()
            .and_then(|here| here.files.as_deref())
            .or(self.sources)
    }

    fn load(
        &mut self,
        dir: &Directories,
        target: &Target,
    ) -> Result<(PathBuf, Arc<str>, Option<bands::Location>), ModuleError> {
        let (file, location) = match target {
            Target::Module(name) => {
                let sources = self
                    .bands
                    .current
                    .as_ref()
                    .and_then(|here| here.files.as_deref())
                    .or(self.sources);
                (dir.select(name, sources, &mut *self.disk_candidate)?, None)
            }
            Target::Band(route) => {
                let (location, path) = self.bands.select(route.clone(), self.sources)?;
                let file = location.root.join(path);
                if self.sources.is_none() {
                    (self.disk_candidate)(&file);
                }
                (file, Some(location))
            }
        };
        let sources = match &location {
            Some(location) => location.files.as_deref().or(self.sources),
            None => self.files(),
        };
        if !self.active.is_empty()
            && files::identity(&file, sources).is_ok_and(|key| self.active.contains(&key))
        {
            return Err(ModuleError::Cycle(file));
        }
        let source = match sources {
            Some(files) => files
                .get(&file)
                .ok_or_else(|| ModuleError::MissingBand(file.clone()))?
                .clone(),
            None => fs::read_to_string(&file)
                .map_err(|e| {
                    if location.is_some() && e.kind() == std::io::ErrorKind::NotFound {
                        ModuleError::MissingBand(file.clone())
                    } else {
                        ModuleError::Io(file.clone(), e.kind())
                    }
                })?
                .into(),
        };
        Ok((file, source, location))
    }

    fn prepare_child(
        &mut self,
        parent: Option<&Path>,
        file: &Path,
        source: Arc<str>,
        header: Arc<HeaderInfo>,
        site: &Node,
        location: Option<bands::Location>,
    ) -> Result<Prepared, Diagnostic> {
        // No disk identity is needed until a selected operator requires
        // discovery in its own file. Include the entry on the first descent.
        if self.active.is_empty()
            && let Some(root) = parent.and_then(|p| files::identity(p, self.files()).ok())
        {
            self.active.insert(root);
        }
        let failure = |reason| error(site, Cause::ModuleLoad(Box::new(reason)));
        let sources = match &location {
            Some(location) => location.files.as_deref().or(self.sources),
            None => self.files(),
        };
        let key = files::identity(file, sources)
            .map_err(|e| failure(ModuleError::Io(file.into(), e.kind())))?;
        if !self.active.insert(key.clone()) {
            return Err(failure(ModuleError::Cycle(file.into())));
        }
        let before = location.map(|loc| self.bands.current.replace(loc));
        let child = self.parse(source.clone(), header, Some(file));
        if let Some(old) = before {
            self.bands.current = old;
        }
        self.active.remove(&key);
        let locate = |mut issue: Diagnostic| {
            issue
                .source
                .get_or_insert_with(|| SourceFile(Arc::new((file.into(), source.clone()))));
            issue
        };
        let child = child.map_err(locate)?;
        // Missing powers can make the consumer's own header or body fail,
        // masking the bad target. Leave unrelated syntax to the linker.
        if child.0.resolved_operators().len() != child.0.header().operators().len() {
            validate(&child.0).map_err(locate)?;
        }
        Ok(child)
    }
}

#[derive(PartialEq, Eq)]
enum Target {
    Module(String),
    Band(bands::Route),
}

struct Selection {
    site: Node,
    names: Vec<(String, String)>,
    globs: Vec<HashSet<String>>,
}

impl Selection {
    fn imports(&self, name: &str, explicit: &HashSet<String>) -> bool {
        self.names.iter().any(|(_, alias)| alias == name) || self.opens(name, explicit)
    }

    fn opens(&self, name: &str, explicit: &HashSet<String>) -> bool {
        !explicit.contains(name) && self.globs.iter().any(|excluded| !excluded.contains(name))
    }

    fn spellings(&self, name: &str, explicit: &HashSet<String>) -> Vec<String> {
        let mut result = Vec::new();
        if self.opens(name, explicit) {
            result.push(name.to_owned());
        }
        for (original, alias) in &self.names {
            if original == name && !result.contains(alias) {
                result.push(alias.clone());
            }
        }
        result
    }
}

// A standalone 'mod name;' ends scan_header's preamble. Both it and
// 'use mod name::...' must select the same file and the same operators.
fn requests(root: &Node) -> Result<Vec<(Target, Selection)>, Diagnostic> {
    let mut modules = HashSet::new();
    let mut uses = Vec::new();
    for node in root.children() {
        match node.kind() {
            K::ModDeclaration
                if !node.children().any(|n| {
                    matches!(n.kind(), K::IndentedStatementBlock | K::TestModuleMarker)
                }) =>
            {
                if let Ok(name) = identifier(&node) {
                    modules.insert(name);
                }
            }
            K::UseDeclaration => {
                let Ok(request) = Request::parse(&node) else {
                    continue;
                };
                if let Some(route) = request.route.clone() {
                    if request.names.is_empty() {
                        uses.push((Target::Band(route), node, request));
                    }
                } else if let [name] = request.names.as_slice() {
                    if file_import(&node).is_some() {
                        modules.insert(name.clone());
                    }
                    uses.push((Target::Module(name.clone()), node, request));
                }
            }
            _ => {}
        }
    }
    let mut out: Vec<(Target, Selection)> = Vec::new();
    for (name, node, request) in uses {
        if let Target::Module(child) = &name
            && !modules.contains(child)
        {
            continue;
        }
        let index = out.iter().position(|(n, _)| n == &name).unwrap_or_else(|| {
            out.push((
                name,
                Selection {
                    site: node.clone(),
                    names: Vec::new(),
                    globs: Vec::new(),
                },
            ));
            out.len() - 1
        });
        let selected = &mut out[index].1;
        if let Some(glob) = &request.glob {
            selected.globs.push(exclusions(glob)?);
        }
        named_imports(&node, request.single, request.end, |name, alias| {
            selected
                .names
                .push((name.clone(), alias_name(name, alias)?));
            Ok(())
        })?;
    }
    Ok(out)
}

pub(in super::super) fn project(
    file: &ParsedFile,
    infixes: Infixes,
) -> Result<surface::Surface, Diagnostic> {
    let mut result = surface::project(file)?;
    if !file.header().operators().is_empty() {
        result.root = surface::operator_bindings(&result.root, file.header())?;
    }
    result.sites.infixes = infixes;
    Ok(result)
}
