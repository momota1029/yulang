//! §2.2–4. Collect module boundaries before resolving any value.
//! Each value is identified by a declaration position in the linked
//! stream. Qualification cannot accidentally expose a later private
//! shadow of an exported value. See Fresh.ModuleScope.
use super::{Cause, Diagnostic, K, Node, Prelude, error, identifier, one, tokens, unsupported};
use std::{
    collections::{HashMap, HashSet},
    fs,
    path::{Path, PathBuf},
    rc::Rc,
};

mod bands;
mod bundled;
mod chapters;
mod conversions;
use super::prelude::ScriptModule;
use super::surface::Sites;
mod file_names;
mod statements;
pub(super) use file_names::NameInsertion;
pub(super) use statements::{Flat, Statements};
mod files;
pub(super) type Sources = HashMap<PathBuf, std::sync::Arc<str>>;
use files::Directories;

pub(super) use files::ParsedFiles;
#[cfg(not(target_family = "wasm"))]
pub(super) use files::Search;

pub(super) trait ChildParser {
    // Observe disk dependencies before selection, even for missing and
    // ambiguous modules that never produce a child syntax tree.
    fn disk_candidate(&mut self, _path: &Path) {}

    fn child(
        &mut self,
        lib: &Prelude,
        id: usize,
        file: &super::SourceFile,
        sources: Option<&Sources>,
        input: infix::ChildInput<'_, '_>,
    ) -> Result<super::surface::Surface, Diagnostic>;
    fn finish(&mut self, _count: usize) {}
}

impl ChildParser for ParsedFiles {
    fn child(
        &mut self,
        lib: &Prelude,
        id: usize,
        file: &super::SourceFile,
        sources: Option<&Sources>,
        input: infix::ChildInput<'_, '_>,
    ) -> Result<super::surface::Surface, Diagnostic> {
        self.read(id, file, || input.surface(lib, file, sources))
    }
    fn finish(&mut self, count: usize) {
        self.truncate(count);
    }
}

mod effects;
mod enums;
mod imports;
pub(super) mod infix;
mod reexports;
mod role_names;
mod spellings;
mod types;
pub(super) use effects::{Names as EffectNames, Slot as EffectSlot};
pub(super) use imports::{Imports, implicit_values, library_keys, operation_exports};
use reexports::{Aliases, Origin, Pending};
pub(super) use spellings::{NameFilter, NameMap};

#[derive(Default)]
pub(super) struct Link {
    entry: Option<Node>,
    band_targets: HashMap<Node, usize>,
    infixes: HashMap<Node, infix::Infixes>,
    programs: HashMap<ScriptModule, usize>,
    program_roots: HashMap<Node, usize>,
    // The body of each module, in a file or in an indented block.
    module_bodies: HashMap<Node, usize>,
    pub control_names: bool,
    pub needs_site_checks: bool,
    pattern_type_starts: rustc_hash::FxHashMap<Node, std::sync::Arc<[rowan::TextSize]>>,
    pub parser_actions: bool,
    pub args: bool,
    pub float_rows: bool,
    pub hdf5: bool,
    pub read_stream: bool,
    pub math: bool,
    chapters: chapters::Chapters,
    pub libraries: std::collections::BTreeSet<&'static str>,
    items: Statements,
    pub flat: bool,
    // §3b.5. These patterns bind distinct projections of one
    // initializer. Simple aliases still share a single declaration key.
    projected: HashSet<usize>,
    // Type-only headers have no initialization position. Constructors
    // share the lexical stream with values, even though their declarations
    // do not execute initializers.
    structures: NameMap<StructureDeclaration>,
    // Includes aliases and ambiguous globs in every lexical scope.
    constructor_names: NameFilter,
    // The path of each enum by its key. Its constructors have no slot.
    enums: HashMap<String, String>,
    // Acts and errors by key, and the module names that denote them.
    effects: HashMap<String, effects::Effect>,
    effect_names: Rc<effects::Names>,
    pub annotations: Rc<HashMap<Node, StructureAnnotation>>,
    pub bands: super::access::Bands,
    imported_reference: bool,
    type_alias_names: HashSet<String>,
    // The module and the name of each transparent alias that is exported.
    exported_types: Vec<super::aliases::Target>,
    pub type_aliases: super::aliases::Aliases,
    pub alias_records: Vec<Node>,
    // Keep this lexical choice at the annotation, not at the site that
    // later specializes a function carrying the annotation.
    shadowed_std_types: HashSet<Node>,
    // Qualified operation arms use the same lexical module as calls.
    // Only paths that chose a linked module need to be recorded here.
    pub lexical_arm_exports: Rc<HashMap<Node, String>>,
    // Some only after a full preorder traversal of exactly self.items.
    pub catch_arms: Option<Vec<Node>>,
    pub headers: Vec<Node>,
    role_names: role_names::Restricted,
    result_imports: HashMap<usize, Imports>,
    cast_imports: Vec<conversions::Import>,
    construction_uses: std::cell::OnceCell<Box<conversions::Readers>>,
    pub preamble: Preamble,
    pub sources: Vec<(Node, super::SourceFile)>,
    #[cfg(not(target_family = "wasm"))]
    pub searches: Vec<Search>,
    #[cfg(not(target_family = "wasm"))]
    pub disk_entry: Option<PathBuf>,
    source_indices: HashMap<Node, usize>,
    owners: Vec<usize>,
    scopes: Vec<Scope>,
    widened: HashSet<String>,
    // Test modules are deliberately not installed as public namespaces.
    test_modules: Vec<(usize, String)>,
    test_reads: Option<Box<TestReads>>,
}

#[derive(Default)]
pub(super) struct Preamble {
    opened: Vec<super::prelude::Headers>,
    pub named_roles: Vec<String>,
    pub declarations: Vec<Node>,
}

impl Preamble {
    pub fn open(&mut self, lib: &Prelude, path: &str) -> Result<bool, Diagnostic> {
        use super::prelude::Headers;
        let Some(header) = Headers::resolve(path) else {
            return Ok(false);
        };
        if !self.opened.contains(&header) {
            self.declarations
                .extend(lib.bundled(header.module())?.children());
            self.opened.push(header);
        }
        Ok(true)
    }

    pub fn math(&self) -> bool {
        self.opened.contains(&super::prelude::Headers::Math)
    }
}

struct StructureDeclaration {
    name: String,
    arity: Option<usize>,
}

impl StructureDeclaration {
    fn read(item: &Node, name: String) -> Self {
        let arity = (item.kind() == K::StructDeclaration).then(|| {
            item.children()
                .find(|n| n.kind() == K::DeclarationTypeParameterList)
                .map_or(0, |list| tokens(&list).count())
        });
        Self { name, arity }
    }
}

#[derive(Clone)]
pub(super) enum StructureAnnotation {
    StandardReference,
    Bare(String),
    Applied(String),
    // The unapplied input of an arrow, whose head this node also holds.
    Input(String),
}

impl StructureAnnotation {
    /// The structure that heads a type, applied or not.
    pub fn owner(&self) -> Option<&str> {
        match self {
            Self::Bare(owner) | Self::Applied(owner) => Some(owner),
            Self::Input(_) | Self::StandardReference => None,
        }
    }
}

struct TestReads {
    active: std::cell::Cell<bool>,
    positions: BindingSlots,
    edges: std::cell::RefCell<Vec<Vec<usize>>>,
}

#[derive(Debug, PartialEq, Eq)]
pub enum ModuleError {
    #[cfg(not(target_family = "wasm"))]
    Realm(super::realm::Error),
    RemoteNeedsFile(String),
    MissingBand(PathBuf),
    BandConflict(PathBuf),
    NoDirectory(String),
    Missing(PathBuf, PathBuf),
    Conflict(PathBuf, PathBuf),
    Cycle(PathBuf),
    Io(PathBuf, std::io::ErrorKind),
}

// A file may expose several names from one pattern. Keep each internal
// key with its binder, so all uses borrow the same spelling. FileNames
// also keeps these entries across verified insertions of fresh names.
#[derive(Clone)]
#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
struct Local {
    position: usize,
    key: String,
}

impl Local {
    // §3c.6. Reading a cell and passing its reference use one lexical
    // key in both flat files and files with imported modules.
    fn key_name(mut name: String) -> String {
        if name.starts_with('&') {
            name.replace_range(..1, "$");
        }
        name
    }

    fn new(position: usize, projection: Option<&str>) -> Self {
        let mut buffer = itoa::Buffer::new();
        let digits = buffer.format(position);
        let mut key =
            String::with_capacity(1 + digits.len() + projection.map_or(0, |s| 1 + s.len()));
        key.push('@');
        key.push_str(digits);
        if let Some(name) = projection {
            key.push(':');
            key.push_str(name);
        }
        Self { position, key }
    }
}

// Local::new emits the canonical decimal spelling of an ordinary
// module slot. Keep that contiguous range implicit. Flat names and
// projections are still explicit and retain their insertion precedence.
pub(super) struct BindingSlots {
    positional: usize,
    named: HashMap<String, usize>,
}

impl BindingSlots {
    pub(super) fn get(&self, key: &str) -> Option<usize> {
        if let Some(&position) = self.named.get(key) {
            return Some(position);
        }
        let digits = key.strip_prefix('@')?;
        let position = digits.parse::<usize>().ok()?;
        (position < self.positional && itoa::Buffer::new().format(position) == digits)
            .then_some(position)
    }
}

#[test]
fn only_generated_keys_address_implicit_slots() {
    let mut slots = BindingSlots {
        positional: 103,
        named: HashMap::new(),
    };
    let mut explicit = (0..slots.positional)
        .map(|i| (Local::new(i, None).key, i))
        .collect::<HashMap<_, _>>();
    for (name, pos) in [("@1:x", 1), ("x", 2), ("@5", 3)] {
        slots.named.insert(name.into(), pos);
        explicit.insert(name.into(), pos);
    }
    for name in explicit.keys().map(String::as_str).chain([
        "",
        "@",
        "@+1",
        "@-1",
        "@00",
        "@01",
        "@1:y",
        "@1 ",
        "@103",
        "@18446744073709551616",
    ]) {
        assert_eq!(slots.get(name), explicit.get(name).copied(), "{name}");
    }
    slots.positional = 0;
    assert_eq!(slots.get("@0"), None);
    assert_eq!(slots.get("x"), Some(2));
}

type Locals = HashMap<String, Vec<Local>>;

#[derive(Default)]
struct Scope {
    // Only a user source band introduces an external visibility boundary.
    // The bundled modules and synthetic import tables share their existing
    // export surface across every importing file.
    band: Option<usize>,
    band_name: Option<String>,
    type_scope_root: Option<Node>,
    // The first position that this module or one inside it can hold.
    start: usize,
    enum_globs: Vec<String>,
    enums: HashMap<String, usize>,
    effects: HashMap<String, usize>,
    // Transparent aliases. They have no position in the stream.
    types: HashSet<String>,
    // The enclosing file's projection, also for its inline modules.
    control_names: bool,
    parent: Option<usize>,
    segment: Option<(String, bool)>,
    manuscript: Option<usize>,
    external: bool,
    children: HashMap<String, (usize, bool)>,
    local: Rc<Locals>,
    exported: HashMap<String, usize>,
    imports: Imports,
    aliases: Aliases,
}

#[derive(Clone, Copy)]
pub(super) struct At<'a> {
    pub link: &'a Link,
    pub position: usize,
}

// §2.4. The parser keeps the marker on UseTree. File discovery must
// run before the ordinary import pass, even in a file with no other mod.
fn file_import(node: &Node) -> Option<Node> {
    if node.kind() != K::UseDeclaration {
        return None;
    }
    let tree = node.first_child()?;
    (tree.kind() == K::UseTree && tokens(&tree).any(|t| t.kind() == K::ModKw)).then_some(tree)
}

pub(super) fn needs_link(node: Node) -> bool {
    node.kind() == K::ModDeclaration
        || bands::qualified(&node)
        || file_import(&node).is_some()
        || bundled::request(&node).is_some()
        || (node.kind() == K::UseDeclaration
            && imports::Request::parse(&node).is_ok_and(|r| {
                r.role_module().is_some()
                        || r.reference_names(&node).is_some()
                        // The simple glob installs the parser preamble.
                        // Selections need both value and effect slots.
                        || (matches!(r.library(), Some((_, super::prelude::Module::Parse)))
                            && super::declarations::glob(&node).is_err())
            }))
        || (node.kind() == K::UseDeclaration
            && reexports::visibility(&node).is_some()
            && imports::Request::parse(&node)
                .ok()
                .is_some_and(|r| r.library().is_some() || r.names.is_empty() && r.single.is_some()))
}

// Declaration positions survive edits to bodies. Keep the key separate
// from the red nodes used for locations in this revision.
#[derive(Default)]
pub(super) struct FileNames {
    headers: Vec<Option<rowan::GreenNode>>,
    names: Rc<Locals>,
}

impl Link {
    pub fn pattern_type_starts(&self, root: &Node) -> Option<&[rowan::TextSize]> {
        self.pattern_type_starts.get(root).map(AsRef::as_ref)
    }

    pub fn infix(&self, site: &Node, symbol: &str) -> Option<&yu_syntax::HeaderOperator> {
        self.file_infixes(site)?.get(symbol)
    }

    // Dependency collection reads many occurrences in a single file.
    pub fn file_infixes(&self, site: &Node) -> Option<&HashMap<String, yu_syntax::HeaderOperator>> {
        if self.infixes.is_empty() {
            return None;
        }
        Some(&self.infixes.get(&site.ancestors().last()?)?.names)
    }

    pub(super) fn uses_band_routes(&self) -> bool {
        !self.band_targets.is_empty()
    }

    pub(super) fn uses_typeset(&self) -> bool {
        self.programs.contains_key(&ScriptModule::Typeset)
    }

    // §2.1. Imports are already resolved by the script loader. Reuse
    // module lookup for local forward references and lexical shadowing.
    pub fn file_scope<'a>(
        items: &[Node],
        cache: Option<(&FileNames, &mut FileNames, &mut usize)>,
        saved_name: impl Fn(usize) -> Option<&'a str>,
    ) -> Result<Self, Diagnostic> {
        let local = if let Some((old, next, count)) = cache {
            let mut bindings = 0;
            next.headers = items
                .iter()
                .map(|n| {
                    if n.kind() == K::BindingStatement {
                        bindings += 1;
                        binding_header(&n.green()).map(ToOwned::to_owned)
                    } else {
                        None
                    }
                })
                .collect();
            if old.headers == next.headers {
                *count = old.names.len();
                next.names = old.names.clone();
            } else {
                next.names = Rc::new(Self::binders(
                    items,
                    saved_name,
                    old.names.len().min(bindings),
                )?);
            }
            next.names.clone()
        } else {
            Rc::new(Self::binders(items, saved_name, 0)?)
        };
        Ok(Self::file_frame(Statements::Ready(items.to_vec()), local))
    }

    fn file_frame(items: Statements, local: Rc<Locals>) -> Self {
        Self {
            entry: items.entry(),
            flat: true,
            owners: vec![0; items.len()],
            items,
            scopes: vec![Scope {
                local,
                ..Scope::default()
            }],
            ..Self::default()
        }
    }

    pub(super) fn file_binding_count(&self) -> usize {
        if self.flat {
            self.scopes[0].local.len()
        } else {
            0
        }
    }

    pub(super) fn file_binding(&self, name: &str) -> bool {
        self.flat && self.scopes[0].local.contains_key(name)
    }

    // A verified extension has exactly one local per file name. Only
    // return its current statement after lexical lookup chose this key.
    pub(super) fn file_local(&self, name: &str, key: &str) -> Option<(usize, &Node)> {
        if !self.flat {
            return None;
        }
        let [local] = self.scopes[0].local.get(name)?.as_slice() else {
            return None;
        };
        (local.key == key).then(|| (local.position, &self.items[local.position]))
    }

    fn binders<'a>(
        items: &[Node],
        saved_name: impl Fn(usize) -> Option<&'a str>,
        capacity: usize,
    ) -> Result<Locals, Diagnostic> {
        let mut local = Locals::with_capacity(capacity);
        for (position, item) in items.iter().enumerate() {
            if let Some(name) = super::yumark::anchor_name(item) {
                let ids = local
                    .entry(name.clone())
                    .or_insert_with(|| Vec::with_capacity(1));
                if ids.iter().any(|local| {
                    let i = local.position;
                    super::yumark::anchor_name(&items[i]).is_some()
                        || super::script::exports::public(&items[i])
                }) {
                    return Err(error(item, Cause::Duplicate(name)));
                }
                ids.push(Local::new(position, Some(&name)));
                continue;
            }
            if item.kind() != K::BindingStatement {
                continue;
            }
            let mut add = |name| {
                let name = Local::key_name(name);
                let slot = Local::new(position, Some(&name));
                local
                    .entry(name)
                    .or_insert_with(|| Vec::with_capacity(1))
                    .push(slot);
            };
            // Only a retained single-name function can supply a name.
            // Keep its new ordinal and the original order of private shadows.
            if let Some(name) = saved_name(position) {
                add(name.to_owned());
            } else {
                let head = item.first_child().ok_or_else(|| unsupported(item))?;
                let pattern = one(&head, K::Pattern)?;
                for name in super::binders::names(&pattern)? {
                    add(name);
                }
            }
        }
        Ok(local)
    }

    pub fn collect(
        lib: &Prelude,
        root: &Node,
        path: Option<&Path>,
        test: bool,
        sites: &Sites,
        sources: Option<&Sources>,
        parsed: Option<&mut (dyn ChildParser + 'static)>,
        #[cfg(not(target_family = "wasm"))] lock: Option<&mut super::realm::Lock>,
    ) -> Result<Self, Diagnostic> {
        let mut link = Link {
            entry: Some(root.clone()),
            ..Link::default()
        };
        let mut pending = Vec::new();
        let mut active = HashSet::new();
        let mut bands = bands::Bands {
            entry: path,
            #[cfg(not(target_family = "wasm"))]
            lock,
            #[cfg(not(target_family = "wasm"))]
            resolution: sites.infixes.resolution.clone(),
            ..Default::default()
        };
        let folder = path.and_then(|p| Directories::for_file(p, 0));
        if let Some(file) = path.and_then(|p| files::identity(p, sources).ok()) {
            #[cfg(not(target_family = "wasm"))]
            if sources.is_none() {
                link.disk_entry = Some(file.clone());
            }
            bands.roots.insert(file.clone(), 0);
            active.insert(file);
        }
        let mut loader = Loader {
            bands,
            lib,
            test,
            link: &mut link,
            pending: &mut pending,
            active,
            sources,
            parsed,
        };
        loader.collect(None, root, folder.as_ref(), sites)?;
        if let Some(parsed) = loader.parsed {
            parsed.finish(loader.link.sources.len());
        }
        // The loader now owns every selected source. Keep only the operator
        // metadata needed for grouping, including the fast path for none.
        link.infixes.retain(|_, ops| {
            ops.children.clear();
            #[cfg(not(target_family = "wasm"))]
            {
                ops.resolution = None;
            }
            ops.active()
        });
        // Module segments are installed by mount after each child is
        // collected. Qualify constructors only once the path is complete.
        for i in 0..link.items.len() {
            let item = &link.items[i];
            if matches!(item.kind(), K::StructDeclaration | K::TypeDeclaration) {
                let local = identifier(item)?;
                link.constructor_names.include(&local);
                let at = link.at(i);
                let name = at.qualified_name(&local, false).unwrap();
                link.structures
                    .insert(at.key(), StructureDeclaration::read(item, name));
            } else if item.kind() == K::EnumDeclaration {
                let at = link.at(i);
                let name = at.qualified_name(&identifier(item)?, false).unwrap();
                link.enums.insert(at.key(), name);
            } else if matches!(item.kind(), K::ActDeclaration | K::ErrorDeclaration) {
                link.declare_effect(i)?;
            }
        }
        link.resolve_imports(lib, pending)?;
        link.collect_effect_names()?;
        link.resolve_chapters()?;
        if !link.type_alias_names.is_empty() {
            (link.type_aliases, link.alias_records) = link.collect_type_aliases()?;
            link.link_alias_types()?;
        }
        for frame in &link.scopes {
            if !link.structures.is_empty() || link.imported_reference {
                frame
                    .imports
                    .include_constructors(&link.structures, &mut link.constructor_names);
            }
            if frame.imports.has_named()
                && let Some((id, name)) =
                    frame
                        .local
                        .iter()
                        .map(|(name, ids)| (ids[0].position, name))
                        .chain(frame.enums.iter().map(|(name, &id)| (id, name)))
                        .filter(|(_, name)| frame.imports.conflicts(name))
                        .chain(
                            frame.effects.iter().map(|(name, &id)| (id, name)).filter(
                                |(_, name)| frame.imports.conflicts(&effects::bracketed(name)),
                            ),
                        )
                        .min_by_key(|p| p.0)
            {
                let site = &link.items[id];
                return Err(link.locate(site, error(site, Cause::Duplicate(name.clone()))));
            }
        }
        // Open row inference may defer a type it cannot represent. Resolve
        // names first so a private or ambiguous annotation cannot disappear
        // on that path, even in an unused declaration.
        if link.imported_reference
            || !link.type_alias_names.is_empty()
            || !link.structures.is_empty()
            || link.scopes.iter().any(|scope| !scope.children.is_empty())
        {
            // A negative spelling test is conclusive only if the table
            // includes ambiguous imports as well as all constructors.
            let mut candidates = link.constructor_names.clone();
            for alias in &link.type_alias_names {
                candidates.include(alias);
            }
            let filter = !link.structures.is_empty() || link.imported_reference;
            let mut arms = Vec::new();
            for i in 0..link.items.len() {
                let item = link.items[i].clone();
                super::surface::visit_matching(
                    &item,
                    |k, _, node| match k {
                        K::CatchArm => true,
                        K::TypeExpression => !filter || annotation_candidate(node, &candidates),
                        _ => false,
                    },
                    |ty, in_row| {
                        if ty.kind() == K::CatchArm {
                            if let Some((pattern, key)) = link
                                .at(i)
                                .linked_arm_export(&ty)
                                .map_err(|e| link.locate(&ty, e))?
                            {
                                Rc::make_mut(&mut link.lexical_arm_exports).insert(pattern, key);
                            }
                            arms.push(ty);
                            return Ok(());
                        }
                        let (annotation, shadows_std) = link
                            .resolve_annotation(lib, i, &ty, in_row)
                            .map_err(|e| link.locate(&ty, e))?;
                        if shadows_std {
                            link.shadowed_std_types.insert(ty.clone());
                        }
                        if let Some(owner) = annotation {
                            Rc::make_mut(&mut link.annotations).insert(ty, owner);
                        }
                        Ok(())
                    },
                )?;
            }
            link.catch_arms = Some(arms);
        }
        if link.imported_reference
            || !link.structures.is_empty()
            || link.lexical_module(0, "std").is_some()
        {
            // An impl has no initializer slot, but its annotations still
            // belong to the lexical module where the impl is defined.
            for i in 0..link.headers.len() {
                let header = link.headers[i].clone();
                if header.kind() != K::ImplDeclaration {
                    continue;
                }
                super::surface::visit_selected(
                    &header,
                    |k, in_row| k == K::TypeExpression && !in_row,
                    |ty, _| {
                        let (annotation, shadows_std) =
                            link.header_type(&ty).map_err(|e| link.locate(&ty, e))?;
                        if shadows_std {
                            link.shadowed_std_types.insert(ty.clone());
                        }
                        if let Some(annotation) = annotation {
                            Rc::make_mut(&mut link.annotations).insert(ty, annotation);
                        }
                        Ok(())
                    },
                )?;
            }
        }
        Ok(link)
    }

    pub fn structure(&self, key: &str) -> Option<&str> {
        self.structures.get(key).map(|decl| decl.name.as_str())
    }

    pub fn local_structure(
        &self,
        position: Option<usize>,
        name: &str,
        site: &Node,
    ) -> Result<Option<&str>, Diagnostic> {
        // When tracing tests even a value encountered by a constructor
        // probe records an initializer edge. Preserve that lookup too.
        if self.structures.is_empty()
            || self.test_reads.is_none() && !self.constructor_names.may_contain(name)
        {
            return Ok(None);
        }
        let key = match position {
            Some(i) => self.at(i).lookup(name, site)?,
            None => match self.header_owner(site) {
                Some(owner) => self.header_key(owner, name, site, &|| false)?,
                None => None,
            },
        };
        Ok(key.and_then(|key| self.structure(key)))
    }

    // Type annotations may be revisited at a call site in a different
    // module. Use the declaration containing the original annotation.
    pub fn structure_annotation(&self, ty: &Node) -> Option<&str> {
        match self.annotations.get(ty)? {
            StructureAnnotation::Bare(owner) => Some(owner),
            StructureAnnotation::Applied(_)
            | StructureAnnotation::Input(_)
            | StructureAnnotation::StandardReference => None,
        }
    }

    // An endpoint of an arrow. The node of the input also carries the
    // arrow, so it is not a use of the structure as the whole type.
    pub fn endpoint_structure(&self, ty: &Node) -> Option<&str> {
        match self.annotations.get(ty)? {
            StructureAnnotation::Bare(owner) | StructureAnnotation::Input(owner) => Some(owner),
            StructureAnnotation::Applied(_) | StructureAnnotation::StandardReference => None,
        }
    }

    pub fn applied_structure_annotation(&self, ty: &Node) -> Option<&str> {
        match self.annotations.get(ty)? {
            StructureAnnotation::Applied(owner) => Some(owner),
            StructureAnnotation::Bare(_)
            | StructureAnnotation::Input(_)
            | StructureAnnotation::StandardReference => None,
        }
    }

    pub fn imports_reference(
        &self,
        position: Option<usize>,
        name: &str,
        site: &Node,
    ) -> Result<bool, Diagnostic> {
        if !self.imported_reference
            || self.test_reads.is_none() && !self.constructor_names.may_contain(name)
        {
            return Ok(false);
        }
        Ok(self.value_key(position, name, site, || false)? == Some(super::prelude::REFERENCE_KEY))
    }

    fn impl_scope(&self, site: &Node) -> Option<usize> {
        if !site.ancestors().any(|n| n.kind() == K::ImplDeclaration) {
            return None;
        }
        self.declaring_source_scope(site)
    }

    fn declaring_source_scope(&self, site: &Node) -> Option<usize> {
        for node in site.ancestors() {
            if let Some(&id) = self.module_bodies.get(&node) {
                return Some(id);
            }
            if self.entry.as_ref() == Some(&node) {
                return Some(0);
            }
        }
        None
    }

    // A positionless impl still belongs to its declaring namespace.
    // General header linking is separate; select only the two standard
    // reference spellings and namespaces carrying a standard re-export.
    fn header_path_origin(
        &self,
        site: &Node,
        root: &str,
        tails: &[Node],
    ) -> Result<Option<Origin>, Diagnostic> {
        if root == "builtin" || (root != "std" && !self.imported_reference) {
            return Ok(None);
        }
        let Some(scope) = self.impl_scope(site) else {
            return Ok(None);
        };
        if self.lexical_module(scope, root).is_none() {
            return Ok(None);
        }
        let Some((leaf, parents)) = tails.split_last() else {
            return Ok(None);
        };
        let name = identifier(leaf)?;
        let mut path = vec![root.to_owned()];
        for part in parents {
            path.push(identifier(part)?);
        }
        let result = self
            .namespace(scope, &path, site)
            .and_then(|from| self.export_origin(from, scope, &name, leaf));
        if name == "ref" && Prelude::reference_module(&path.join("::")) {
            // A missing, private or ambiguous lexical member must not
            // fall through to the compiler's bundled namespace.
            return result.map(Some);
        }
        Ok(result
            .ok()
            .filter(|origin| origin.key == super::prelude::REFERENCE_KEY))
    }

    pub fn header_reference_key(
        &self,
        site: &Node,
        root: &str,
        tails: &[Node],
    ) -> Result<Option<String>, Diagnostic> {
        Ok(self.header_path_origin(site, root, tails)?.map(|o| o.key))
    }

    fn header_type(&self, ty: &Node) -> Result<(Option<StructureAnnotation>, bool), Diagnostic> {
        let Ok(root) = identifier(ty) else {
            return Ok((None, false));
        };
        let mut parts = ty.children().peekable();
        parts.next_if(|n| n.kind() == K::BracketRow);
        if !parts.peek().is_some_and(|n| n.kind() == K::TypePathTail) {
            if self.imports_reference(None, &root, ty)? {
                return Ok((Some(StructureAnnotation::StandardReference), false));
            }
            return Ok((self.header_structure(ty)?, false));
        }
        let path: Vec<_> =
            std::iter::from_fn(|| parts.next_if(|n| n.kind() == K::TypePathTail)).collect();
        let Some(origin) = self.header_path_origin(ty, &root, &path)? else {
            return Ok((self.header_structure(ty)?, false));
        };
        self.check_type_origin(&origin, path.last())?;
        self.type_for_key(ty, parts, &origin.key, root == "std")
    }

    // The head of an impl names a role, and roles have their own table.
    fn header_structure(&self, ty: &Node) -> Result<Option<StructureAnnotation>, Diagnostic> {
        let role = ty.parent().is_some_and(|n| match n.kind() {
            K::ImplDescription => true,
            K::ImplDeclaration => !n.children().any(|c| c.kind() == K::ImplDescription),
            _ => false,
        });
        match self.header_owner(ty) {
            Some(owner) if !role && !self.structures.is_empty() => self.alias_structure(owner, ty),
            _ => Ok(None),
        }
    }

    pub fn reference_annotation(&self, ty: &Node) -> bool {
        matches!(
            self.annotations.get(ty),
            Some(StructureAnnotation::StandardReference)
        )
    }

    pub fn shadows_standard_type(&self, ty: &Node) -> bool {
        self.shadowed_std_types.contains(ty)
    }

    fn resolve_annotation(
        &self,
        lib: &Prelude,
        i: usize,
        ty: &Node,
        in_row: bool,
    ) -> Result<(Option<StructureAnnotation>, bool), Diagnostic> {
        let mut parts = ty.children().peekable();
        parts.next_if(|n| n.kind() == K::BracketRow);
        let qualified = parts.peek().is_some_and(|n| n.kind() == K::TypePathTail);
        if !qualified
            && self.structures.is_empty()
            && self.enums.is_empty()
            && !self.imported_reference
            && self.type_alias_names.is_empty()
        {
            return Ok((None, false));
        }
        // The selected occurrence is a TypeExpression. Unlike expression
        // names it never uses a synthetic spelling from a parent node.
        let green = ty.green();
        let Some(name) = super::identifier_token(&green, ty.kind()) else {
            return Ok((None, false));
        };
        let bare = !qualified
            && !in_row
            && parts.peek().is_none()
            && super::has_tokens(ty, [K::Identifier]);
        let input = !qualified
            && !in_row
            && parts.peek().is_some_and(|n| n.kind() == K::TypeArrowTail)
            && super::has_tokens(ty, [K::Identifier]);
        if (bare || input) && self.type_aliases.contains_at(ty, name) {
            // The nearer transparent declaration hides an outer
            // nominal declaration. It owns no constructor slot.
            return Ok((None, false));
        }
        if !qualified && (self.names_enum(self.owners[i], name, ty) || self.names_error(name, ty)) {
            // Its table holds the identity. It has no constructor slot.
            return Ok((None, false));
        }
        if qualified && !self.effects.is_empty() {
            let tails = ty.children().filter(|n| n.kind() == K::TypePathTail);
            let path = effects::path(name.to_owned(), &tails.collect::<Vec<_>>())?;
            if in_row && self.effect_names.names(&path, ty) || self.names_error(&path, ty) {
                return Ok((None, false));
            }
        }
        let hidden_alias = bare
            && self.type_alias_names.contains(name)
            && !lib.exports.declared_type(name)
            && !matches!(
                name,
                "_" | "any"
                    | "never"
                    | "unit"
                    | "ref"
                    | "list"
                    | "array"
                    | "range"
                    | "path"
                    | "char"
            );
        let missing = || {
            // Dormant functions must not turn an out-of-scope alias
            // into an unreported open type. Other unknown spellings
            // retain the existing linked inference behavior.
            if hidden_alias {
                let mut issue = error(ty, Cause::Unknown(name.to_owned()));
                if super::yumark::command_site(ty).is_none()
                    && let Some(token) = tokens(ty).next()
                {
                    issue.range = token.text_range().into();
                }
                Err(issue)
            } else {
                Ok((None, false))
            }
        };
        let at = self.at(i);
        let path_key;
        let key = if !qualified {
            let Some(key) = at.lookup(name, ty)? else {
                return missing();
            };
            key
        } else {
            if !at.has_module(name) {
                return Ok((None, false));
            }
            // Keep the existing row conversion when it could resolve
            // nominal payloads; do not extend value lookup to effect heads.
            if in_row && self.structures.is_empty() {
                return Ok((None, name == "std"));
            }
            let path: Vec<_> =
                std::iter::from_fn(|| parts.next_if(|n| n.kind() == K::TypePathTail)).collect();
            let origin = at.path_origin(ty, &path)?;
            if !in_row {
                self.check_type_origin(&origin, path.last())?;
            }
            path_key = at.resolved(origin.key);
            &path_key
        };
        // An applied nominal arrow input does not have a whole-type
        // annotation. Keep its lexical shadow of the implicit reference
        // name so field-kind witnesses cannot mistake it for a row.
        let shadows_std = (qualified && name == "std")
            || (!qualified && name == "ref" && self.structures.contains_key(key));
        let annotation = self.type_for_key(ty, parts, key, shadows_std)?;
        if hidden_alias && annotation.0.is_none() && !key.starts_with("std::") {
            return missing();
        }
        Ok(annotation)
    }

    fn check_type_origin(&self, origin: &Origin, leaf: Option<&Node>) -> Result<(), Diagnostic> {
        if origin
            .position
            .is_some_and(|i| self.items[i].kind() == K::BindingStatement)
            && let Some(leaf) = leaf
        {
            return Err(error(leaf, Cause::Unknown(identifier(leaf)?)));
        }
        Ok(())
    }

    fn type_for_key(
        &self,
        ty: &Node,
        mut parts: std::iter::Peekable<impl Iterator<Item = Node>>,
        key: &str,
        shadows_std: bool,
    ) -> Result<(Option<StructureAnnotation>, bool), Diagnostic> {
        if key == super::prelude::REFERENCE_KEY {
            return Ok((Some(StructureAnnotation::StandardReference), shadows_std));
        }
        let Some(decl) = self.structures.get(key) else {
            return Ok((None, shadows_std));
        };
        if parts.peek().is_none() {
            return Ok((
                Some(StructureAnnotation::Bare(decl.name.clone())),
                shadows_std,
            ));
        }
        if parts.peek().is_some_and(|n| n.kind() == K::TypeArrowTail) {
            return Ok((
                Some(StructureAnnotation::Input(decl.name.clone())),
                shadows_std,
            ));
        }
        // The resolver knows the number of parameters, not their types.
        let mut count = 0;
        for part in parts {
            if part.kind() != K::TypeApplyArgument {
                return Ok((None, shadows_std));
            }
            count += 1;
        }
        if let Some(arity) = decl.arity
            && count != arity
        {
            return Err(Diagnostic::type_arity(ty, arity, count));
        }
        Ok((
            Some(StructureAnnotation::Applied(decl.name.clone())),
            shadows_std,
        ))
    }

    // An initializer may supply several distinct keys. A waiting function
    // or a test reading any of them depends on that one declaration.
    pub(super) fn binding_slots(&self) -> BindingSlots {
        let mut slots = BindingSlots {
            positional: if self.flat { 0 } else { self.items.len() },
            named: HashMap::new(),
        };
        if !self.flat && self.projected.is_empty() {
            return slots;
        }
        for scope in &self.scopes {
            for local in scope.local.values().flatten() {
                if self.flat || self.projected.contains(&local.position) {
                    slots.named.insert(local.key.clone(), local.position);
                }
            }
        }
        slots
    }

    // Record the same resolved keys as the compiler. In particular a
    // qualified access or an alias may refer to a shadowed declaration.
    pub fn trace_tests(&mut self) {
        self.test_reads = Some(Box::new(TestReads {
            active: std::cell::Cell::new(true),
            positions: self.binding_slots(),
            edges: std::cell::RefCell::new(vec![Vec::new(); self.items.len()]),
        }));
    }

    pub(super) fn tracing_tests(&self) -> bool {
        self.test_reads.is_some()
    }

    // A private shape query can look up additional names. Only the
    // actual check contributes dependencies to the test runner.
    pub fn without_test_reads<T>(&self, f: impl FnOnce() -> T) -> T {
        let Some(reads) = &self.test_reads else {
            return f();
        };
        let prior = reads.active.replace(false);
        let result = f();
        reads.active.set(prior);
        result
    }

    pub fn test_edges(&self) -> Vec<Vec<usize>> {
        self.test_reads.as_ref().unwrap().edges.take()
    }

    pub fn test_cases(&self) -> Vec<(usize, String, Node)> {
        let mut cases = Vec::new();
        for (owner, label) in &self.test_modules {
            let frame = &self.scopes[*owner];
            let mut path = vec![label.as_str()];
            let mut parent = frame.parent;
            while let Some(i) = parent {
                let scope = &self.scopes[i];
                if let Some((name, _)) = &scope.segment {
                    path.push(name);
                }
                parent = scope.parent;
            }
            path.reverse();
            let path = path.join("::");
            let start = cases.len();
            // A destructuring test has one initializer even if the
            // pattern binds no names, or several.
            for &id in &self.projected {
                if self.owners[id] == *owner {
                    let item = &self.items[id];
                    let pat = item.first_child().unwrap().first_child().unwrap();
                    cases.push((
                        id,
                        format!("{path}::{}", pat.text().to_string().trim()),
                        item.clone(),
                    ));
                }
            }
            for (name, ids) in frame.local.iter() {
                for local in ids {
                    let id = local.position;
                    // Helpers still participate in name resolution and in the
                    // dependency paths from a test to its initializers.
                    let item = &self.items[id];
                    if item.kind() == K::BindingStatement
                        && !function(item)
                        && !self.projected.contains(&id)
                    {
                        cases.push((id, format!("{path}::{name}"), item.clone()));
                    }
                }
            }
            cases[start..].sort_unstable_by_key(|case| case.0);
        }
        cases
    }

    pub fn stream<'a>(link: Option<&'a Link>, root: &'a Node) -> impl Iterator<Item = Node> + 'a {
        link.is_none()
            .then(|| root.children())
            .into_iter()
            .flatten()
            .chain(link.into_iter().flat_map(|l| l.items.all().iter().cloned()))
    }

    // A lone reference import may also have a Link. Only separate
    // namespaces or file-specific operators require keeping its context.
    pub fn nested_scopes(&self) -> bool {
        self.scopes.len() > 1 || !self.infixes.is_empty()
    }

    // A declaration in a candidate file still needs the ordinary lexical
    // check. Keep declaration order, including interleaved child modules.
    pub fn control_items(&self) -> impl Iterator<Item = &Node> {
        self.items
            .all()
            .iter()
            .zip(&self.owners)
            .filter_map(|(item, &id)| self.scopes[id].control_names.then_some(item))
    }

    // Only later declarations in this same lexical scope can refine
    // a weak result. No module is loaded or initialized by the query.
    pub fn subsequent(&self, position: usize) -> impl Iterator<Item = (usize, &Node)> {
        self.items
            .all()
            .iter()
            .enumerate()
            .skip(position + 1)
            .filter(move |(i, _)| self.owners[*i] == self.owners[position])
    }

    pub fn value_stream(&self) -> Option<&[Node]> {
        // Bundled programs have the same declaration keys as user files.
        // Nominal layouts must have an unqualified owner in the entry
        // or a bundled source. Child namespaces still require relocation.
        // Only the terminal families with checked sites are available.
        ((self.headers.is_empty() && self.structures.is_empty()
            || self.scopes.len() == 1 + self.programs.len())
            && self.type_alias_names.is_empty()
            && self
                .libraries
                .iter()
                .all(|&p| matches!(p, "std::io::file" | "std::time"))
            && !self.imported_reference
            && !self.float_rows
            && !self.hdf5
            && !self.read_stream
            && !self.math)
            .then(|| self.items.all())
    }

    // Zero is reserved for the entry file. Nonzero ids address the
    // immutable revisions retained by an instrumented script.
    pub fn source_id(&self, site: &Node) -> usize {
        if self.sources.is_empty() {
            return 0;
        }
        let root = site.ancestors().last().unwrap();
        self.source_indices.get(&root).map_or(0, |i| i + 1)
    }

    // A site from the prelude must not be attributed to the user's file.
    pub fn source_of(&self, site: &Node) -> Option<Option<super::SourceFile>> {
        let root = site.ancestors().last()?;
        if self.entry.as_ref() == Some(&root) {
            return Some(None);
        }
        self.source_indices
            .get(&root)
            .map(|&i| Some(self.sources[i].1.clone()))
    }

    pub fn locate(&self, site: &Node, mut d: Diagnostic) -> Diagnostic {
        if d.source.is_none() && !self.sources.is_empty() {
            d.source = self.source_of(site).flatten();
        }
        d
    }

    // Role and impl declarations are headers without initializer slots.
    // A helper in a default body belongs to the declaration's module.
    fn header_owner(&self, site: &Node) -> Option<usize> {
        site.ancestors()
            .find(|n| matches!(n.kind(), K::ImplDeclaration | K::RoleDeclaration))
            .and_then(|header| self.declaring_source_scope(&header))
    }

    // Read a name in a header like a name in a statement of its module.
    // Its place in the text stands for the position that it lacks.
    fn header_key(
        &self,
        owner: usize,
        name: &str,
        site: &Node,
        prebound: &dyn Fn() -> bool,
    ) -> Result<Option<&str>, Diagnostic> {
        let mut scope = Some(owner);
        let mut inner: Option<usize> = None;
        while let Some(i) = scope {
            let frame = &self.scopes[i];
            if let Some(ids) = frame.local.get(name) {
                let k = ids.partition_point(|local| match inner {
                    Some(child) => local.position < self.scopes[child].start,
                    None => {
                        self.items[local.position].text_range().start() <= site.text_range().start()
                    }
                });
                return Ok(self.local_key(ids, k, None, prebound));
            }
            if let Some(key) = frame.imports.lookup(name, site)?
                && !types::is_key(key)
            {
                return Ok(Some(key));
            }
            inner = Some(i);
            scope = frame.parent;
        }
        Ok(None)
    }

    // The written type of an ordinary lambda or nested binder may
    // lack an initializer slot. Its namespace is still its source module.
    pub fn source_path_scope(&self, site: &Node) -> Option<PathScope<'_>> {
        Some(PathScope {
            link: self,
            owner: self.declaring_source_scope(site)?,
            position: None,
        })
    }

    pub fn path_scope(&self, position: Option<usize>, site: &Node) -> Option<PathScope<'_>> {
        let owner = match position {
            Some(i) => self.owners[i],
            None => self.header_owner(site)?,
        };
        Some(PathScope {
            link: self,
            owner,
            position,
        })
    }

    // A companion body can fall between two initializer positions.
    // Its lexical predecessor is not the binding being initialized.
    // Only a forward lookup in this scope can need the ambient binding.
    pub fn result_member(
        &self,
        position: Option<usize>,
        name: &str,
        site: &Node,
    ) -> Result<Option<&str>, Diagnostic> {
        let Some(scope) = position
            .and_then(|i| self.owners.get(i).copied())
            .or_else(|| self.header_owner(site))
        else {
            return Ok(None);
        };
        match self.result_imports.get(&scope) {
            None => Ok(None),
            Some(imports) => imports.lookup(name, site),
        }
    }

    pub fn value_key(
        &self,
        position: Option<usize>,
        name: &str,
        site: &Node,
        prebound: impl Fn() -> bool,
    ) -> Result<Option<&str>, Diagnostic> {
        if !self.flat {
            if let Some(i) = position {
                return self.at(i).lookup(name, site);
            }
            let Some(owner) = self.header_owner(site) else {
                return Ok(None);
            };
            // A constructor name in a header still travels through the
            // nominal declaration table, not an initialized value slot.
            let key = self.header_key(owner, name, site, &prebound)?;
            return Ok(key.filter(|k| !self.structures.contains_key(*k)));
        }
        if position.is_none() && self.items.get(0).and_then(Node::parent) != site.ancestors().last()
        {
            return Ok(None);
        }
        Ok(self.scopes[0].local.get(name).and_then(|ids| {
            let k = match position {
                Some(i) => ids.partition_point(|local| local.position <= i),
                None => ids.partition_point(|local| {
                    self.items[local.position].text_range().start() <= site.text_range().start()
                }),
            };
            self.local_key(ids, k, position, prebound)
        }))
    }

    fn local_key<'a>(
        &self,
        ids: &'a [Local],
        k: usize,
        current: Option<usize>,
        prebound: impl FnOnce() -> bool,
    ) -> Option<&'a str> {
        // §2.1, §2.4. A local function header outranks a prelude glob
        // even before its body. Existing value bindings stay lexical.
        if k == 0 && prebound() && !function(&self.items[ids[0].position]) {
            return None;
        }
        let mut local = &ids[k.saturating_sub(1)];
        let id = local.position;
        if Some(id) == current
            && self.items[id].kind() == K::BindingStatement
            && !function(&self.items[id])
        {
            // A value does not bind its own RHS.
            local = &ids[k.checked_sub(2)?];
        }
        Some(&local.key)
    }

    pub fn at(&self, position: usize) -> At<'_> {
        At {
            link: self,
            position,
        }
    }

    fn lexical_module(&self, mut owner: usize, name: &str) -> Option<usize> {
        loop {
            let frame = &self.scopes[owner];
            if let Some(&(module, _)) = frame.children.get(name) {
                return Some(module);
            }
            owner = frame.parent?;
        }
    }

    // The caller has checked the file origin once for the whole item.
    // Inline modules still require the lexical scope of the written site.
    pub fn visible_modules_at(&self, site: &Node) -> Option<impl Fn(&str) -> bool + '_> {
        let owner = self.declaring_source_scope(site)?;
        Some(move |name: &str| self.lexical_module(owner, name).is_some())
    }

    // A file that only declares types has no statement from which its
    // scope could take the root.
    pub fn set_empty_file_root(&mut self, root: &Node) {
        debug_assert!(self.flat);
        if self.entry.is_none() {
            self.entry = Some(root.clone());
        }
    }

    pub(super) fn shadows_bundled_std(&self, position: Option<usize>, site: &Node) -> bool {
        let owner = position
            .and_then(|i| self.owners.get(i).copied())
            .or_else(|| self.declaring_source_scope(site));
        owner.is_some_and(|owner| self.lexical_module(owner, "std").is_some())
    }

    // Startup imports scanned from the entry file use its module scope.
    pub fn shadows_entry_library(&self, path: &str) -> bool {
        let head = path.split_once("::").map_or(path, |(head, _)| head);
        self.lexical_module(0, head).is_some()
    }

    // §2.6. The qualifier is a direct token of UseTree. Change only
    // where lookup starts. The declaration still belongs to the
    // original owner, including its access rights and source position.
    fn import_start(&self, mut owner: usize, site: &Node) -> usize {
        if site
            .children()
            .any(|node| node.kind() == K::UseTree && tokens(&node).any(|t| t.kind() == K::BandKw))
        {
            while let Some(parent) = self.scopes[owner].parent {
                owner = parent;
            }
        }
        owner
    }

    fn namespace(&self, owner: usize, path: &[String], site: &Node) -> Result<usize, Diagnostic> {
        let Some((head, rest)) = path.split_first() else {
            return Err(unsupported(site));
        };
        let mut current = self
            .lexical_module(owner, head)
            .ok_or_else(|| error(site, Cause::Unknown(head.clone())))?;
        for name in rest {
            let Some(&(next, true)) = self.scopes[current].children.get(name) else {
                return Err(error(site, Cause::Unknown(name.clone())));
            };
            current = next;
        }
        Ok(current)
    }

    fn qualified_name(&self, mut current: usize, name: &str, public: bool) -> Option<String> {
        if self.flat {
            // file_scope has one unnamed root and no module segments.
            return Some(name.to_owned());
        }
        let mut path = vec![name];
        while let Some(parent) = self.scopes[current].parent {
            if let Some((segment, exported)) = &self.scopes[current].segment {
                if public && parent != 0 && !exported {
                    return None;
                }
                path.push(segment);
            } else if public {
                return None;
            } else if let Some((_, name)) = self.test_modules.iter().find(|(i, _)| *i == current) {
                path.push(name);
            }
            current = parent;
        }
        // §2.4. Only paths rooted at the entry belong to its public types.
        // Bundled programs, like other bands, have independent roots.
        // An explicit re-export is named from the importing scope.
        if public && current != 0 {
            return None;
        }
        if let Some(label) = &self.scopes[current].band_name {
            path.push(label);
        }
        path.reverse();
        Some(path.join("::"))
    }
}

impl<'a> At<'a> {
    // Only a contiguous stretch of the same lexical module can share
    // a local environment. Keep the actual linked index for each use.
    pub fn scope_tail(self) -> impl Iterator<Item = (usize, &'a Node)> {
        let start = self.position + 1;
        let owner = self.link.owners[self.position];
        (start..)
            .zip(&self.link.items.all()[start..])
            .take_while(move |&(i, _)| self.link.owners[i] == owner)
    }

    pub fn is_declaration(self, site: &Node) -> bool {
        self.link.items.get(self.position) == Some(site)
    }

    pub fn has_module(self, name: &str) -> bool {
        self.scope().has_module(name)
    }

    fn linked_arm_export(self, arm: &Node) -> Result<Option<(Node, String)>, Diagnostic> {
        let mut parts = arm.children();
        let Some(pattern) = parts.next().filter(|n| n.kind() == K::Pattern) else {
            return Ok(None);
        };
        if !parts.next().is_some_and(|n| n.kind() == K::Pattern) {
            return Ok(None); // A value arm has no continuation pattern.
        }
        let mut head = pattern.children();
        let Some(name) = head.next().filter(|n| n.kind() == K::IdentifierPattern) else {
            return Ok(None);
        };
        let tails: Vec<_> = head
            .take_while(|n| n.kind() == K::PatternPathTail)
            .collect();
        let Some(leaf) = tails.last() else {
            return Ok(None);
        };
        if !self.has_module(&identifier(&name)?) {
            return Ok(None);
        }
        let owner = effects::path(identifier(&name)?, &tails[..tails.len() - 1])?;
        if self.link.effect_names.names(&owner, &name) {
            // The catalog resolves an operation of an act of a module.
            return Ok(None);
        }
        let origin = self.path_origin(&name, &tails)?;
        if origin.position.is_some() {
            // These linked declarations are ordinary values and types.
            // A function value cannot supply a static operation key.
            return Err(error(leaf, Cause::InvalidHandler));
        }
        Ok(Some((pattern, origin.key)))
    }

    // Internal keys never become part of a user-facing identifier.
    pub fn key(self) -> String {
        Local::new(self.position, None).key
    }

    // Match namespace(): the entry scope can name direct children;
    // every subsequent segment must itself be exported.
    pub fn public_name(self, name: &str) -> Option<String> {
        self.qualified_name(name, true)
    }

    fn qualified_name(self, name: &str, public: bool) -> Option<String> {
        self.link
            .qualified_name(self.link.owners[self.position], name, public)
    }

    // Headers publish the slot at this exact position. A normal lexical
    // read can select an earlier private shadow or record a dependency.
    pub fn declaration_key(self, name: &str) -> std::borrow::Cow<'a, str> {
        if self.link.flat
            && let Some(ids) = self.link.scopes[0].local.get(name)
            && let Ok(index) = ids.binary_search_by_key(&self.position, |local| local.position)
        {
            return std::borrow::Cow::Borrowed(&ids[index].key);
        }
        std::borrow::Cow::Owned(self.binding_key(name))
    }

    pub fn binding_key(self, name: &str) -> String {
        let distinct = self.link.flat || self.projected();
        Local::new(self.position, distinct.then_some(name)).key
    }

    pub fn projected(self) -> bool {
        self.link.projected.contains(&self.position)
    }

    fn resolved<S: AsRef<str>>(self, key: S) -> S {
        if let Some(reads) = &self.link.test_reads
            && reads.active.get()
            && let Some(id) = reads.positions.get(key.as_ref())
        {
            reads.edges.borrow_mut()[self.position].push(id);
        }
        key
    }

    pub fn lookup(self, name: &str, site: &Node) -> Result<Option<&'a str>, Diagnostic> {
        let mut scope = Some(self.link.owners[self.position]);
        while let Some(i) = scope {
            let frame = &self.link.scopes[i];
            if let Some(ids) = frame.local.get(name) {
                let k = ids.partition_point(|local| local.position <= self.position);
                if let Some(key) = self.link.local_key(ids, k, Some(self.position), || false) {
                    return Ok(Some(self.resolved(key)));
                }
            }
            if let Some(key) = frame.imports.lookup(name, site)?
                && !types::is_key(key)
            {
                return Ok(Some(self.resolved(key)));
            }
            scope = frame.parent;
        }
        Ok(None)
    }

    pub fn path(self, head: &Node, tails: &[Node]) -> Result<String, Diagnostic> {
        self.scope().path(head, tails)
    }

    fn path_origin(self, head: &Node, tails: &[Node]) -> Result<Origin, Diagnostic> {
        self.scope().path_origin(head, tails)
    }

    // Some written types occur inside effect rows, which the linker's
    // general name pass cannot classify as value types. The caller knows
    // this is a type argument, not an effect head.
    pub fn check_written_type_origin(self, ty: &Node) -> Result<(), Diagnostic> {
        let Ok(root) = identifier(ty) else {
            return Ok(());
        };
        if !self.has_module(&root) {
            return Ok(());
        }
        let tails: Vec<_> = ty
            .children()
            .filter(|n| n.kind() == K::TypePathTail)
            .collect();
        if tails.is_empty() {
            return Ok(());
        }
        let origin = self.path_origin(ty, &tails)?;
        self.link.check_type_origin(&origin, tails.last())
    }

    fn path_namespace(self, head: &Node, rest: &[Node]) -> Result<usize, Diagnostic> {
        self.scope().path_namespace(head, rest)
    }

    fn scope(self) -> PathScope<'a> {
        PathScope {
            link: self.link,
            owner: self.link.owners[self.position],
            position: Some(self.position),
        }
    }
}

#[derive(Clone, Copy)]
pub(super) struct PathScope<'a> {
    pub link: &'a Link,
    owner: usize,
    position: Option<usize>,
}

impl PathScope<'_> {
    pub fn has_module(self, name: &str) -> bool {
        self.link.lexical_module(self.owner, name).is_some()
    }

    pub fn path(self, head: &Node, tails: &[Node]) -> Result<String, Diagnostic> {
        let key = self.path_origin(head, tails)?.key;
        if types::is_key(&key)
            && let Some(leaf) = tails.last()
        {
            return Err(error(leaf, Cause::Unknown(identifier(leaf)?)));
        }
        Ok(match self.position {
            Some(i) => self.link.at(i).resolved(key),
            None => key,
        })
    }

    fn path_origin(self, head: &Node, tails: &[Node]) -> Result<Origin, Diagnostic> {
        let (last, rest) = tails.split_last().ok_or_else(|| unsupported(head))?;
        let scope = self.path_namespace(head, rest)?;
        let name = identifier(last)?;
        self.link.export_origin(scope, self.owner, &name, last)
    }

    fn path_namespace(self, head: &Node, rest: &[Node]) -> Result<usize, Diagnostic> {
        let mut path = vec![identifier(head)?];
        for n in rest {
            path.push(identifier(n)?);
        }
        if path[0] == "std"
            && !self.has_module("std")
            && let Some(module) = ScriptModule::resolve(&path.join("::"))
            && let Some(&id) = self.link.programs.get(&module)
        {
            return Ok(id);
        }
        self.link.namespace(self.owner, &path, head)
    }
}

// Mirror the path prefix of resolve_annotation. A qualified lookup
// can fail anywhere in its tail. Unqualified enum and error names can
// only suppress a lookup. Children are visited even on a negative test.
fn annotation_candidate(node: &rowan::GreenNodeData, names: &NameFilter) -> bool {
    let mut parts = node.children().filter_map(|e| e.into_node());
    let first = parts.next();
    let head = if first.is_some_and(|p| p.kind() == K::BracketRow.into()) {
        parts.next()
    } else {
        first
    };
    head.is_some_and(|p| p.kind() == K::TypePathTail.into())
        || super::identifier_token(node, K::TypeExpression)
            .is_some_and(|name| names.may_contain(name))
}

// Header classification needs only the kinds. Creating cursors for
// the same pattern on every lexical lookup would retain no new data.
pub(super) fn binding_header(item: &rowan::GreenNodeData) -> Option<&rowan::GreenNodeData> {
    item.children().find_map(rowan::NodeOrToken::into_node)
}

pub(super) fn function(item: &Node) -> bool {
    binding_header(&item.green()).is_some_and(function_header)
}

pub(super) fn function_header(header: &rowan::GreenNodeData) -> bool {
    header
        .children()
        .find_map(rowan::NodeOrToken::into_node)
        .is_some_and(|p| {
            p.children()
                .filter_map(rowan::NodeOrToken::into_node)
                .any(|c| {
                    c.kind() == K::PatternCallTail.into()
                        || c.kind() == K::PatternMlApplicationTail.into()
                })
        })
}

struct Loader<'a> {
    bands: bands::Bands<'a>,
    lib: &'a Prelude,
    test: bool,
    link: &'a mut Link,
    pending: &'a mut Vec<Pending>,
    active: HashSet<PathBuf>,
    sources: Option<&'a Sources>,
    parsed: Option<&'a mut (dyn ChildParser + 'static)>,
}

impl Loader<'_> {
    fn collect(
        &mut self,
        parent: Option<usize>,
        root: &Node,
        folder: Option<&Directories>,
        sites: &Sites,
    ) -> Result<usize, Diagnostic> {
        let id = self.link.scopes.len();
        self.link.scopes.push(Scope {
            band: match parent {
                Some(p) => self.link.scopes[p].band,
                None if self.link.program_roots.contains_key(root) => None,
                None => Some(id),
            },
            parent,
            type_scope_root: Some(root.clone()),
            start: self.link.items.len(),
            control_names: sites.control_names,
            ..Default::default()
        });
        self.link.module_bodies.insert(root.clone(), id);
        // An inline module belongs to the tree of its enclosing file.
        if root.parent().is_none()
            && let Some(band) = self.link.scopes[id].band
        {
            self.link.bands.insert(root.clone(), band);
        }
        if sites.infixes.active() || sites.infixes.has_imports() {
            self.link
                .infixes
                .insert(root.clone(), sites.infixes.clone());
        }
        // Inline modules are covered by their enclosing file's projection.
        self.link.control_names |= sites.control_names;
        self.link.needs_site_checks |= sites.needs_site_checks;
        if let Some(starts) = &sites.pattern_type_starts {
            self.link
                .pattern_type_starts
                .insert(root.clone(), starts.clone());
        }
        self.link.parser_actions |= sites.parser_actions;
        self.collect_chapters(id, root, folder, sites)?;
        for n in root.children() {
            let node = match n.kind() {
                K::Statement => n.first_child().ok_or_else(|| unsupported(&n))?,
                K::BlockStatementSeparator => continue,
                _ => n,
            };
            match node.kind() {
                K::ModDeclaration => {
                    let is_test = node.children().any(|n| n.kind() == K::TestModuleMarker);
                    if is_test && !self.test {
                        continue;
                    }
                    let name = if is_test {
                        // Number all test modules in discovery order, as
                        // Y2 discover_test_modules does for anonymous ones.
                        let ordinal = self.link.test_modules.len() + 1;
                        let label = tokens(&node)
                            .find(|t| t.kind() == K::Identifier)
                            .map(|t| t.text().to_owned())
                            .unwrap_or_else(|| format!("<test#{ordinal}>"));
                        self.link.test_modules.push((self.link.scopes.len(), label));
                        None
                    } else {
                        Some(identifier(&node)?)
                    };
                    let child = if let Some(block) = node
                        .children()
                        .find(|n| n.kind() == K::IndentedStatementBlock)
                    {
                        let next = folder.map(|base| base.inline(name.as_deref().unwrap_or("")));
                        let inline = Sites {
                            control_names: sites.control_names,
                            ..Default::default()
                        };
                        self.collect(Some(id), &block, next.as_ref(), &inline)?
                    } else if let Some(name) = &name {
                        self.file(id, folder, name, &node)?
                    } else {
                        return Err(unsupported(&node));
                    };
                    if let Some(name) = name {
                        self.mount(id, name, child, &node)?;
                    }
                    continue;
                }
                K::ActDeclaration | K::ErrorDeclaration => self.effect(id, &node)?,
                K::RoleDeclaration if parent.is_none() => {
                    if self.link.scopes[id].band.is_some() {
                        self.link.role_names.record(&node, id)?;
                    }
                    self.link.headers.push(node);
                    continue;
                }
                // §6.2. Loading a module makes its impls candidates. One
                // that only its own module may see needs a narrower table.
                K::ImplDeclaration
                    if parent.is_none() || !tokens(&node).any(|t| t.kind() == K::MyKw) =>
                {
                    self.link.headers.push(node);
                    continue;
                }
                K::UseDeclaration => {
                    if bands::qualified(&node) {
                        let route = imports::Request::parse(&node)?
                            .route
                            .ok_or_else(|| unsupported(&node))?;
                        let target = self.band(id, route, &node)?;
                        self.link.band_targets.insert(node.clone(), target);
                    } else if let Some(tree) = file_import(&node) {
                        let path = tree
                            .first_child()
                            .filter(|p| p.kind() == K::UsePath)
                            .ok_or_else(|| unsupported(&tree))?;
                        let name = tokens(&path)
                            .next()
                            .filter(|t| t.kind() == K::Identifier)
                            .ok_or_else(|| unsupported(&path))?
                            .text()
                            .to_owned();
                        let child = self.file(id, folder, &name, &node)?;
                        self.mount(id, name, child, &node)?;
                    }
                    self.pending.push(Pending {
                        owner: id,
                        before: self.link.items.len(),
                        node,
                    });
                    continue;
                }
                K::EnumDeclaration => self.enumeration(id, &node)?,
                K::BindingStatement | K::StructDeclaration | K::TypeDeclaration => {
                    if super::aliases::declaration(&node) {
                        self.type_alias(id, &node)?;
                        continue;
                    }
                    let index = self.link.items.len();
                    let (head, names) = if node.kind() != K::BindingStatement {
                        (node.clone(), vec![node.clone()])
                    } else {
                        let head = node.first_child().ok_or_else(|| unsupported(&node))?;
                        let pat = one(&head, K::Pattern)?;
                        let callable = function(&node);
                        let names = if !callable
                            && let Some(names) = super::script::scalar_alias_names(&pat)
                        {
                            super::binders::distinct(&pat)?;
                            names
                        } else if !callable
                            && pat.first_child().is_some_and(|n| {
                                matches!(
                                    n.kind(),
                                    K::ParenthesizedPattern | K::RecordPattern | K::ListPattern
                                )
                            })
                            && (tokens(&head).any(|t| t.kind() == K::MyKw)
                                || super::script::product_binding(&pat))
                        {
                            self.link.projected.insert(index);
                            super::binders::sites(&pat)?
                        } else {
                            vec![
                                pat.first_child()
                                    .filter(|n| n.kind() == K::IdentifierPattern)
                                    .ok_or_else(|| unsupported(&pat))?,
                            ]
                        };
                        (head, names)
                    };
                    let public = if node.kind() == K::BindingStatement {
                        super::binders::published(&head.green())
                    } else {
                        reexports::declared(&node).is_some()
                    };
                    let projected = self.link.projected.contains(&index);
                    let scope = &mut self.link.scopes[id];
                    for binder in names {
                        let name =
                            if !public && (projected || binder.kind() == K::IdentifierPattern) {
                                Local::key_name(super::binders::spelling(&binder)?)
                            } else {
                                identifier(&binder)?
                            };
                        if binder.kind() == K::PatternAliasTail && name == "_" {
                            continue;
                        }
                        Rc::make_mut(&mut scope.local)
                            .entry(name.clone())
                            .or_insert_with(|| Vec::with_capacity(1))
                            .push(Local::new(index, projected.then_some(&name)));
                        if public && scope.exported.insert(name.clone(), index).is_some() {
                            return Err(error(&binder, Cause::Duplicate(name)));
                        }
                    }
                }
                K::Manuscript => {
                    // Give every declared name its own normal, file-scoped
                    // slot. Its source node remains in the suspended body.
                    for site in sites.declarations(root) {
                        let name =
                            super::yumark::anchor_name(&site).ok_or_else(|| unsupported(&site))?;
                        let index = self.link.items.len();
                        let scope = &mut self.link.scopes[id];
                        if scope.exported.insert(name.clone(), index).is_some() {
                            return Err(error(&site, Cause::Duplicate(name)));
                        }
                        Rc::make_mut(&mut scope.local)
                            .entry(name)
                            .or_insert_with(|| Vec::with_capacity(1))
                            .push(Local::new(index, None));
                        self.link.owners.push(id);
                        self.link.items.push(site);
                    }
                    self.link.chapters.children |= parent.is_some();
                    self.link.scopes[id].manuscript = Some(self.link.items.len());
                }
                K::OperatorChain
                | K::PostfixIfExpression
                | K::ForStatement
                | K::CastDeclaration => {}
                _ => return Err(unsupported(&node)),
            }
            self.link.owners.push(id);
            self.link.items.push(node);
        }
        self.link.check_exported_types(id, root)?;
        Ok(id)
    }

    // The name of an enum is a type and a path, so it hides no value of
    // the same spelling. Exports do share one table.
    fn enumeration(&mut self, id: usize, node: &Node) -> Result<(), Diagnostic> {
        let name = identifier(node)?;
        let index = self.link.items.len();
        let scope = &mut self.link.scopes[id];
        if reexports::declared(node).is_some()
            && scope.exported.insert(name.clone(), index).is_some()
            || scope.enums.insert(name.clone(), index).is_some()
        {
            return Err(error(node, Cause::Duplicate(name)));
        }
        Ok(())
    }

    fn effect(&mut self, id: usize, node: &Node) -> Result<(), Diagnostic> {
        let head = effects::head(node)?;
        let name = identifier(&head)?;
        let index = self.link.items.len();
        let scope = &mut self.link.scopes[id];
        if scope.effects.insert(name.clone(), index).is_some() {
            return Err(error(&head, Cause::Duplicate(name)));
        }
        if reexports::declared(node).is_some() {
            scope.exported.insert(effects::bracketed(&name), index);
        }
        Ok(())
    }

    fn mount(
        &mut self,
        id: usize,
        name: String,
        child: usize,
        node: &Node,
    ) -> Result<(), Diagnostic> {
        let visibility = reexports::declared(node);
        let exported = visibility.is_some();
        self.link.scopes[child].external = visibility == Some(true);
        self.link.scopes[child].segment = Some((name.clone(), exported));
        if self.link.scopes[id]
            .children
            .insert(name.clone(), (child, exported))
            .is_some()
        {
            return Err(error(node, Cause::Duplicate(name)));
        }
        Ok(())
    }

    fn file(
        &mut self,
        id: usize,
        folder: Option<&Directories>,
        name: &str,
        node: &Node,
    ) -> Result<usize, Diagnostic> {
        let failure = |e| error(node, Cause::ModuleLoad(Box::new(e)));
        let dir = folder.ok_or_else(|| failure(ModuleError::NoDirectory(name.into())))?;
        let sources = self
            .bands
            .current
            .as_ref()
            .and_then(|r| r.files.as_deref())
            .or(self.sources);
        let file = dir
            .select(name, sources, |path| {
                if let Some(parser) = &mut self.parsed {
                    parser.disk_candidate(path);
                }
            })
            .map_err(failure)?;
        let path = files::identity(&file, sources)
            .map_err(|e| failure(ModuleError::Io(file.clone(), e.kind())))?;
        if self.bands.roots.contains_key(&path) && !self.active.contains(&path) {
            return Err(failure(ModuleError::BandConflict(file)));
        }
        self.bands.members.insert(path.clone());
        #[cfg(not(target_family = "wasm"))]
        if self.sources.is_none() {
            self.link.searches.push(dir.search(name, &path));
        }
        self.read_file(Some(id), file, path, node)
    }

    fn read_file(
        &mut self,
        parent: Option<usize>,
        file: PathBuf,
        path: PathBuf,
        node: &Node,
    ) -> Result<usize, Diagnostic> {
        let failure = |e| error(node, Cause::ModuleLoad(Box::new(e)));
        let sources = self
            .bands
            .current
            .as_ref()
            .and_then(|r| r.files.as_deref())
            .or(self.sources);
        let io = |e: std::io::Error| failure(ModuleError::Io(file.clone(), e.kind()));
        if !self.active.insert(path.clone()) {
            return Err(failure(ModuleError::Cycle(file)));
        }
        let infixes = self.link.infixes.get(&node.ancestors().last().unwrap());
        let preloaded = infixes.and_then(|ops| ops.children.get(&file));
        let prepared = preloaded
            .and_then(|child| child.prepared.as_deref())
            .cloned();
        let text = match (preloaded, sources) {
            (Some(child), _) => child.source.clone(),
            (_, Some(files)) => files[&path].clone(),
            _ => fs::read_to_string(&path).map_err(io)?.into(),
        };
        let original = super::SourceFile(std::sync::Arc::new((file.clone(), text.clone())));
        let locate = |mut d: Diagnostic| {
            if d.source.is_none() {
                d.source = Some(original.clone());
            }
            d
        };
        // Selection, cycle detection, linking and name resolution are run
        // for every revision. Only parsing of identical bytes is shared.
        let input = infix::ChildInput {
            prepared,
            bands: &mut self.bands,
        };
        let source = match &mut self.parsed {
            Some(parser) => parser.child(
                self.lib,
                self.link.sources.len(),
                &original,
                self.sources,
                input,
            ),
            None => input.surface(self.lib, &original, self.sources),
        }
        .map_err(locate)?;
        self.link
            .libraries
            .extend(source.sites.local_libraries.iter().copied());
        self.link.args |= source.args;
        self.link.float_rows |= source.float_rows;
        self.link.hdf5 |= source.hdf5;
        self.link.read_stream |= source.read_stream;
        self.link.math |= source.math;
        if source.net {
            self.link.libraries.insert("std::io::net");
        }
        if source.files {
            self.link.libraries.insert("std::io::file");
        }
        if source.config {
            self.link.libraries.insert("std::text::config");
        }
        if source.time {
            self.link.libraries.insert("std::time");
        }
        let root = source.root;
        self.link
            .source_indices
            .insert(root.clone(), self.link.sources.len());
        self.link.sources.push((root.clone(), original.clone()));
        let dirs = Directories::for_file(&file, self.link.sources.len());
        let child = self
            .collect(parent, &root, dirs.as_ref(), &source.sites)
            .map_err(locate)?;
        self.active.remove(&path);
        Ok(child)
    }
}
