//! File-local operator environments. Only module declarations and use trees
//! participate in discovery. Do not accept or report provisional body syntax.
use super::{
    imports::{Request, alias_name, exclusions, named_imports},
    *,
};
use crate::effect::nominal::syntax::{surface, validate};
use std::{
    hash::{DefaultHasher, Hash, Hasher},
    sync::Arc,
};
use yu_syntax::{
    HeaderOperator, OperatorFixity, ParsedFile, SourceRevision, SyntaxDependencyProvenance,
    SyntaxEnvironmentKey, Visibility, parse_file, scan_header,
};

#[derive(Clone, Default)]
pub(in super::super) struct Infixes {
    pub(super) names: HashMap<String, HeaderOperator>,
    // Link the very same bytes that supplied the selected operators.
    pub(super) children: Sources,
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
        let (parsed, infixes) = self.script_syntax(text, path, sources, |_| {})?;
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
    ) -> Result<(ParsedFile, Infixes), Diagnostic> {
        let header = Arc::new(scan_header(text.clone()));
        let mut file = parse_file(text.clone(), header.clone(), self.syntax.clone());
        let mut infixes = Infixes::default();
        if let Some(dir) = path.and_then(|p| Directories::for_file(p, 0)) {
            let root = Node::new_root(file.green().clone());
            let mut syntax = self.syntax.clone();
            let requests = requests(&root)?;
            // One syntax entry per spelling. Prefer explicit names and leave
            // duplicate declarations or ambiguous glob reads to the linker.
            let explicit: HashSet<_> = requests
                .iter()
                .flat_map(|(_, selection)| selection.names.iter().map(|(_, alias)| alias.clone()))
                .chain(header.operators().iter().map(|op| op.name().to_owned()))
                .collect();
            for (name, selection) in requests {
                // Preserve the loader's error order, cycle checks, and disk
                // dependency tracking. It will report an unsuccessful lookup.
                let Ok(file) = dir.select(&name, sources, &mut disk_candidate) else {
                    continue;
                };
                let source: Arc<str> = match sources {
                    Some(files) => files[&file].clone(),
                    None => match fs::read_to_string(&file) {
                        Ok(text) => text.into(),
                        Err(_) => continue,
                    },
                };
                let dependency = scan_header(source.clone());
                infixes.children.insert(file.clone(), source.clone());
                let mut selected = Vec::new();
                for op in dependency.operators().iter().filter(|op| {
                    op.visibility() != Visibility::Private && op.fixity() == OperatorFixity::Infix
                }) {
                    for alias in selection.spellings(op.name(), &explicit) {
                        if !infixes.names.contains_key(&alias) {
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
            if !Arc::ptr_eq(&syntax, &self.syntax) {
                file = parse_file(text, header.clone(), syntax);
            }
        }
        for op in header
            .operators()
            .iter()
            .filter(|o| o.fixity() == OperatorFixity::Infix)
        {
            infixes.names.insert(op.name().to_owned(), op.clone());
        }
        Ok((file, infixes))
    }
}

struct Selection {
    site: Node,
    names: Vec<(String, String)>,
    globs: Vec<HashSet<String>>,
}

impl Selection {
    fn spellings(&self, name: &str, explicit: &HashSet<String>) -> Vec<String> {
        let mut result = Vec::new();
        if !explicit.contains(name) && self.globs.iter().any(|excluded| !excluded.contains(name)) {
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
