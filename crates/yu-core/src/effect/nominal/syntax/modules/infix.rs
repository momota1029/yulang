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
}

impl Infixes {
    pub(in super::super) fn has_imports(&self) -> bool {
        !self.children.is_empty()
    }

    pub(in super::super) fn active(&self) -> bool {
        !self.names.is_empty()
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
        (parsed, infixes): Prepared,
    ) -> Result<surface::Surface, Diagnostic> {
        validate(&parsed)?;
        let surface = project(&parsed, infixes)?;
        super::super::binders::exports(&surface.root)?;
        Ok(surface)
    }

    pub(in super::super) fn script_syntax(
        &self,
        text: Arc<str>,
        path: Option<&Path>,
        sources: Option<&Sources>,
        mut disk_candidate: impl FnMut(&Path),
    ) -> Result<Prepared, Diagnostic> {
        Discovery {
            lib: self,
            sources,
            disk_candidate: &mut disk_candidate,
            active: HashSet::new(),
        }
        .parse(text.clone(), Arc::new(scan_header(text)), path)
    }
}

struct Discovery<'a> {
    lib: &'a Prelude,
    sources: Option<&'a Sources>,
    disk_candidate: &'a mut dyn FnMut(&Path),
    active: HashSet<PathBuf>,
}

impl Discovery<'_> {
    fn parse(
        &mut self,
        text: Arc<str>,
        header: Arc<HeaderInfo>,
        path: Option<&Path>,
    ) -> Result<Prepared, Diagnostic> {
        let mut file = parse_file(text.clone(), header.clone(), self.lib.syntax.clone());
        let mut infixes = Infixes::default();
        if let Some(dir) = path.and_then(|p| Directories::for_file(p, 0)) {
            let root = Node::new_root(file.green().clone());
            let mut syntax = self.lib.syntax.clone();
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
                let (file, source) = match self.load(&dir, &name) {
                    Ok(child) => child,
                    Err(reason) => {
                        if matches!(reason, ModuleError::Cycle(_))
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
                    op.visibility() != Visibility::Private && op.fixity() == OperatorFixity::Infix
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
            if !Arc::ptr_eq(&syntax, &self.lib.syntax) {
                file = parse_file(text, header.clone(), syntax);
            }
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

    fn load(&mut self, dir: &Directories, name: &str) -> Result<(PathBuf, Arc<str>), ModuleError> {
        let file = dir.select(name, self.sources, &mut *self.disk_candidate)?;
        if !self.active.is_empty()
            && files::identity(&file, self.sources).is_ok_and(|key| self.active.contains(&key))
        {
            return Err(ModuleError::Cycle(file));
        }
        let source = match self.sources {
            Some(files) => files[&file].clone(),
            None => fs::read_to_string(&file)
                .map_err(|e| ModuleError::Io(file.clone(), e.kind()))?
                .into(),
        };
        Ok((file, source))
    }

    fn prepare_child(
        &mut self,
        parent: Option<&Path>,
        file: &Path,
        source: Arc<str>,
        header: Arc<HeaderInfo>,
        site: &Node,
    ) -> Result<Prepared, Diagnostic> {
        // No disk identity is needed until a selected operator requires
        // discovery in its own file. Include the entry on the first descent.
        if self.active.is_empty()
            && let Some(root) = parent.and_then(|p| files::identity(p, self.sources).ok())
        {
            self.active.insert(root);
        }
        let failure = |reason| error(site, Cause::ModuleLoad(Box::new(reason)));
        let key = files::identity(file, self.sources)
            .map_err(|e| failure(ModuleError::Io(file.into(), e.kind())))?;
        if !self.active.insert(key.clone()) {
            return Err(failure(ModuleError::Cycle(file.into())));
        }
        let child = self.parse(source.clone(), header, Some(file));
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
fn requests(root: &Node) -> Result<Vec<(String, Selection)>, Diagnostic> {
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
                if let [name] = request.names.as_slice() {
                    if file_import(&node).is_some() {
                        modules.insert(name.clone());
                    }
                    uses.push((node, request));
                }
            }
            _ => {}
        }
    }
    let mut out: Vec<(String, Selection)> = Vec::new();
    for (node, request) in uses {
        let name = &request.names[0];
        if !modules.contains(name) {
            continue;
        }
        let index = out.iter().position(|(n, _)| n == name).unwrap_or_else(|| {
            out.push((
                name.clone(),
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
        result.root = surface::infix_bindings(&result.root, file.header())?;
    }
    result.sites.infixes = infixes;
    Ok(result)
}
