use super::{
    Argument, Checked, Diagnostic, FieldError, K,
    declarations::Scope,
    entry,
    operators::{self, Infix},
    parse, scan_header, tokens, unsupported,
};
use crate::effect::field::Field;
use std::{
    collections::{HashMap, HashSet},
    hash::{DefaultHasher, Hash, Hasher},
    sync::{Arc, Mutex, OnceLock},
};
use yu_syntax::{
    OperatorFixity, SourceRevision, SyntaxDependencyProvenance, SyntaxDependencySlot,
    SyntaxEnvironment, SyntaxEnvironmentKey,
};

const TESTING: &str = include_str!("../../../../../../lib/std/testing.yu");

/// Resolved exports, shared by every entry compiled against this module.
/// The bundled module uses exactly the same path as a supplied module.
#[derive(Clone, Default)]
pub struct Prelude {
    pub(super) render_site: Option<(&'static str, &'static str)>,
    pub(super) standard_entry: bool,
    pub(super) exports: Arc<Scope>,
    pub(super) standard_junction: bool,
    pub(super) standard_nondet: bool,
    pub(super) standard_fold: bool,
    pub(super) standard_index: bool,
    pub(super) standard_num: bool,
    pub(super) standard_cmp: bool,
    pub(super) standard_flow: bool,
    pub(super) testing: Option<rowan::GreenNode>,
    pub(super) lazy: Arc<operators::Lazy>,
    modules: Arc<Bundled>,
    pub(super) syntax: Arc<SyntaxEnvironment>,
    pub(super) projections: Arc<HashMap<String, String>>,
    pub(super) not: Arc<std::collections::HashSet<String>>,
    pub(super) escapes: Arc<Escapes>,
    pub(super) infix: Arc<HashMap<String, Infix>>,
}

// A parsed library depends on the importing prelude's operators.
// Share syntax and closed schemes only across identical declaration
// prefixes. User imports follow the standard console and control modules.
// Bindings, user operation IDs and VM cells are per image.
#[derive(Default)]
struct Bundled {
    implicit_values: OnceLock<HashMap<String, String>>,
    direct_exports: Mutex<HashMap<&'static str, Option<Arc<DirectExports>>>>,
    scripts: [OnceLock<Library>; ScriptModule::Article as usize + 1],
    manuscript: OnceLock<rowan::GreenNode>,
    references: OnceLock<rowan::GreenNode>,
    chapters: OnceLock<rowan::GreenNode>,
    headers: [OnceLock<rowan::GreenNode>; Headers::Math as usize + 1],
    args: OnceLock<rowan::GreenNode>,
    float_rows: OnceLock<rowan::GreenNode>,
    layout: OnceLock<rowan::GreenNode>,
    resource: OnceLock<rowan::GreenNode>,
    console: OnceLock<rowan::GreenNode>,
    schemes: super::script::LibrarySchemes,
    format: OnceLock<rowan::GreenNode>,
    junction: OnceLock<rowan::GreenNode>,
    nondet: OnceLock<rowan::GreenNode>,
    fold: OnceLock<rowan::GreenNode>,
    flow: OnceLock<rowan::GreenNode>,
    fold_contract: OnceLock<HashMap<String, String>>,
    num: OnceLock<rowan::GreenNode>,
    num_contract: OnceLock<()>,
    cmp_contract: OnceLock<()>,
    strings: OnceLock<rowan::GreenNode>,
    parse: OnceLock<rowan::GreenNode>,
    interfaces: OnceLock<super::script::text::Interfaces>,
    bytes: OnceLock<rowan::GreenNode>,
    path: OnceLock<rowan::GreenNode>,
    config: OnceLock<rowan::GreenNode>,
    result: OnceLock<rowan::GreenNode>,
    list: OnceLock<rowan::GreenNode>,
    int: OnceLock<rowan::GreenNode>,
    range: OnceLock<rowan::GreenNode>,
    file: OnceLock<rowan::GreenNode>,
    net: OnceLock<rowan::GreenNode>,
    time: OnceLock<rowan::GreenNode>,
    opt: OnceLock<rowan::GreenNode>,
}

// Bundled Yulang programs have their own lexical scope. Cache the syntax
// and the loading requirements, never the initialized values.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum ScriptModule {
    Typeset,
    Mark,
    Table,
    AmsTheorem,
    Bibliography,
    Ams,
    AmsArticle,
    AmsMath,
    Jlreq,
    Journal,
    Slides,
    Beamer,
    Latex,
    Drawing,
    Diagram,
    Plot,
    Article,
}

pub(super) struct Library {
    pub root: rowan::GreenNode,
    pub args: bool,
    pub float_rows: bool,
    pub math: bool,
}

impl ScriptModule {
    pub(super) const MODULES: &'static [(&'static str, Self)] = &[
        ("std::mark::typeset", Self::Typeset),
        ("std::yumark::typeset", Self::Typeset),
        ("std::mark", Self::Mark),
        ("std::mark::table", Self::Table),
        ("std::mark::ams::theorem", Self::AmsTheorem),
        ("std::mark::bibliography", Self::Bibliography),
        ("std::mark::ams", Self::Ams),
        ("std::mark::ams::article", Self::AmsArticle),
        ("std::mark::ams::math", Self::AmsMath),
        ("std::mark::jlreq", Self::Jlreq),
        ("std::mark::journal", Self::Journal),
        ("std::mark::slides", Self::Slides),
        ("std::mark::beamer", Self::Beamer),
        ("std::mark::latex", Self::Latex),
        ("std::mark::drawing", Self::Drawing),
        ("std::mark::diagram", Self::Diagram),
        ("std::mark::plot", Self::Plot),
        ("std::mark::article", Self::Article),
        ("std::yumark::article", Self::Article),
    ];
    pub fn resolve(path: &str) -> Option<Self> {
        Self::MODULES
            .iter()
            .find_map(|&(name, module)| (name == path).then_some(module))
    }
    pub fn load(self, lib: &Prelude) -> Result<&Library, Diagnostic> {
        let cache = &lib.modules.scripts[self as usize];
        if let Some(program) = cache.get() {
            return Ok(program);
        }
        let source = match self {
            Self::Typeset => include_str!("../../../../../../lib/std/yumark/typeset.yu"),
            Self::Table => include_str!("../../../../../../lib/std/mark/table.yu"),
            Self::AmsTheorem => include_str!("../../../../../../lib/std/mark/ams/theorem.yu"),
            Self::Bibliography => include_str!("../../../../../../lib/std/mark/bibliography.yu"),
            Self::Ams => include_str!("../../../../../../lib/std/mark/ams.yu"),
            Self::AmsArticle => include_str!("../../../../../../lib/std/mark/ams/article.yu"),
            Self::AmsMath => include_str!("../../../../../../lib/std/mark/ams/math.yu"),
            Self::Jlreq => include_str!("../../../../../../lib/std/mark/jlreq.yu"),
            Self::Latex => include_str!("../../../../../../lib/std/mark/latex.yu"),
            Self::Beamer => include_str!("../../../../../../lib/std/mark/beamer.yu"),
            Self::Slides => include_str!("../../../../../../lib/std/mark/slides.yu"),
            Self::Journal => include_str!("../../../../../../lib/std/mark/journal.yu"),
            Self::Mark => include_str!("../../../../../../lib/std/mark.yu"),
            Self::Drawing => include_str!("../../../../../../lib/std/mark/drawing.yu"),
            Self::Diagram => include_str!("../../../../../../lib/std/mark/diagram.yu"),
            Self::Plot => include_str!("../../../../../../lib/std/mark/plot.yu"),
            Self::Article => include_str!("../../../../../../lib/std/yumark/article.yu"),
        };
        let surface = lib.surface(source.into())?;
        Ok(cache.get_or_init(|| Library {
            root: surface.root.green().into_owned(),
            args: surface.args,
            float_rows: surface.float_rows,
            math: surface.math || surface.math_type,
        }))
    }
}

// Declaration-only libraries enter the same role/instance pass as
// authored headers. No value initializers run when a glob is opened.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Headers {
    Format,
    Html,
    Paper,
    Math,
}

impl Headers {
    pub(super) const MODULES: &'static [(&'static str, Self)] = &[
        ("std::mark::format", Self::Format),
        ("std::yumark::format", Self::Format),
        ("std::mark::html", Self::Html),
        ("std::yumark::html", Self::Html),
        ("std::mark::paper", Self::Paper),
        ("std::yumark::paper", Self::Paper),
        ("std::mark::math", Self::Math),
        ("std::yumark::math", Self::Math),
    ];
    pub fn resolve(path: &str) -> Option<Self> {
        Self::MODULES
            .iter()
            .find_map(|&(name, module)| (name == path).then_some(module))
    }
    fn source(self) -> &'static str {
        match self {
            Self::Format => include_str!("../../../../../../lib/std/yumark/format.yu"),
            Self::Html => include_str!("../../../../../../lib/std/yumark/html.yu"),
            Self::Paper => include_str!("../../../../../../lib/std/yumark/paper.yu"),
            Self::Math => include_str!("../../../../../../lib/std/yumark/math.yu"),
        }
    }
}

pub(super) const REFERENCE_KEY: &str = "std::prelude::ref";

pub(super) enum Module {
    Headers(Headers),
    Manuscript,
    References,
    Chapters,
    Args,
    FloatRows,
    Layout,
    Resource,
    Console,
    Format,
    Junction,
    Nondet,
    Fold,
    Num,
    Flow,
    Strings,
    Parse,
    Bytes,
    Path,
    Config,
    Result,
    List,
    Int,
    Range,
    File,
    Net,
    Time,
    Opt,
}

// Keep the editor's namespace candidates and the compiler's direct
// string match on the same list of executable value modules.
macro_rules! value_modules {
    ($($path:literal => $module:ident),+ $(,)?) => {
        pub(super) const VALUE_PATHS: &'static [&'static str] = &[$($path),+];

        pub(super) fn values(path: &str) -> Option<(&'static str, Self)> {
            match path {
                $($path => Some(($path, Self::$module)),)+
                "std::io" => Some(("std::io::console", Self::Console)),
                _ => None,
            }
        }
    };
}

impl Module {
    value_modules! {
        "std::control::junction" => Junction,
        "std::control::nondet" => Nondet,
        "std::io::file" => File,
        "std::io::net" => Net,
        "std::time" => Time,
        "std::int" => Int,
        "std::data::range" => Range,
        "std::data::list" => List,
        "std::data::opt" => Opt,
        "std::data::result" => Result,
        "std::text::str" => Strings,
        "std::text::bytes" => Bytes,
        "std::text::path" => Path,
        "std::text::config" => Config,
        "std::io::console" => Console,
    }
}

#[derive(Default)]
struct DirectExports {
    types: HashSet<String>,
    names: HashSet<String>,
}

impl Prelude {
    pub(super) fn implicit_values(&self) -> &OnceLock<HashMap<String, String>> {
        &self.modules.implicit_values
    }

    pub(super) fn interfaces(&self) -> &OnceLock<super::script::text::Interfaces> {
        &self.modules.interfaces
    }

    pub(super) fn schemes(&self) -> &super::script::LibrarySchemes {
        &self.modules.schemes
    }

    // The qualified operation and all its prefix aliases have one
    // nominal identity, even when their spellings differ.
    pub(super) fn exit_operation(&self, owner: &str, name: &str) -> Option<&crate::effect::Mark> {
        let op = &self.exports.acts.get(owner)?.operations.get(name)?.mark;
        self.escapes
            .operations
            .values()
            .any(|key| key == op)
            .then_some(op)
    }

    pub fn standard() -> Result<&'static Self, Diagnostic> {
        static LIB: OnceLock<Prelude> = OnceLock::new();
        if let Some(module) = LIB.get() {
            return Ok(module);
        }
        let module = Self::load_standard()?;
        Ok(LIB.get_or_init(|| module))
    }

    pub(super) fn load_standard() -> Result<Self, Diagnostic> {
        let mut module = Self::load(include_str!("../../../../../../lib/std/prelude.yu").into())?;
        module.standard_entry = true;
        let lists = module.bundled(Module::List)?;
        let scope = Arc::get_mut(&mut module.exports).unwrap();
        for item in lists.children().filter(|n| n.kind() == K::EnumDeclaration) {
            scope.declare_view(&item)?;
        }
        Ok(module)
    }

    pub(super) fn reference_module(path: &str) -> bool {
        matches!(path, "std::prelude" | "std::control::var")
    }

    // §8.5. These qualified names export the very same declaration from
    // the installed prelude. A custom prelude does not export either alias.
    pub(super) fn reference_export(&self, path: &str, name: &str) -> bool {
        self.standard_entry
            && Self::reference_module(path)
            && name == "ref"
            && self.exports.structures.contains_key(name)
    }

    // §8.5. This compatibility module has a closed export surface;
    // other standard paths still use their existing resolvers.
    pub(super) fn control_var_export(&self, name: &str) -> Option<bool> {
        self.standard_entry
            .then(|| matches!(name, "var" | "ref") && self.exports.declared_type(name))
    }

    // Only these leaf files have no extra host or prelude exports.
    // Defer if the source contains any declaration we cannot classify.
    fn direct_exports(&self, path: &str) -> Option<Arc<DirectExports>> {
        if !self.standard_entry {
            return None;
        }
        let (key, module) = Module::values(path)?;
        if !matches!(module, Module::Time | Module::Bytes | Module::List) || key != path {
            return None;
        }
        let cached = self.modules.direct_exports.lock().ok()?.get(key).cloned();
        if let Some(exports) = cached {
            return exports;
        }
        let exports = self.bundled(module).ok().and_then(|root| {
            let mut exports = DirectExports::default();
            for item in root.children() {
                if matches!(item.kind(), K::ModDeclaration | K::UseDeclaration) {
                    return None;
                }
                if item.kind() == K::BindingStatement {
                    if super::script::exports::public(&item) {
                        let pattern = super::one(&item.first_child()?, K::Pattern).ok()?;
                        exports.names.extend(super::binders::names(&pattern).ok()?);
                    }
                    continue;
                }
                if !tokens(&item).any(|t| t.kind() == K::PubKw) {
                    continue;
                }
                match item.kind() {
                    K::ActDeclaration
                    | K::EnumDeclaration
                    | K::ErrorDeclaration
                    | K::RoleDeclaration
                    | K::StructDeclaration
                    | K::TypeDeclaration => {
                        let name = super::identifier(&item).ok()?;
                        exports.names.insert(name.clone());
                        exports.types.insert(name);
                    }
                    _ => return None,
                }
            }
            Some(Arc::new(exports))
        });
        self.modules
            .direct_exports
            .lock()
            .ok()?
            .insert(key, exports.clone());
        exports
    }

    pub(super) fn direct_module_type_export(&self, path: &str, name: &str) -> Option<bool> {
        Some(self.direct_exports(path)?.types.contains(name))
    }

    pub(super) fn direct_module_export(&self, path: &str, name: &str) -> Option<bool> {
        Some(self.direct_exports(path)?.names.contains(name))
    }

    // §2.4. Opening the same exports twice keeps their original keys.
    // A supplied prelude need not have re-exported these modules.
    pub(super) fn already_open(&self, path: &str) -> bool {
        match path {
            "std" => true,
            "std::testing" => self.testing.is_some(),
            // §8.5. These exports have their definitions in the 0.2.0-preview prelude.
            "std::prelude"
            | "std::control::var"
            | "std::data::result::result"
            | "std::data::opt"
            | "std::data::opt::opt" => self.standard_entry,
            "std::control::junction" => self.standard_junction,
            "std::control::nondet" => self.standard_nondet,
            "std::control::flow" => self.standard_flow,
            "std::data::fold" => self.standard_fold,
            "std::list" => self.standard_index,
            "std::num" => self.standard_num,
            "std::core::cmp" => self.standard_cmp,
            _ => false,
        }
    }

    /// The supported module consists of public declarations and
    /// public companion globs. An empty prelude disables implicit names.
    pub fn load(text: Arc<str>) -> Result<Self, Diagnostic> {
        let header = Arc::new(scan_header(text.clone()));
        let root = parse(text.clone(), header.clone(), Arc::default())?.root;
        let mut exports = Scope::default();
        let mut standard_junction = false;
        let mut standard_nondet = false;
        let mut standard_fold = false;
        let mut standard_index = false;
        let mut standard_num = false;
        let mut standard_cmp = false;
        let mut standard_flow = false;
        let mut standard_testing = false;
        let mut lazy = operators::Lazy::default();
        let mut infix = HashMap::new();
        let mut prefixes = Vec::new();
        let mut projections = HashMap::new();
        let mut not = std::collections::HashSet::new();
        let mut items = root.children();
        while let Some(node) = items.next() {
            if !tokens(&node).any(|t| t.kind() == K::PubKw) {
                return Err(unsupported(&node));
            }
            if node.kind() == K::OperatorHeader {
                let rhs = items.next().ok_or_else(|| unsupported(&node))?;
                operators::load(
                    &mut infix,
                    &mut prefixes,
                    &mut not,
                    &mut projections,
                    &mut lazy,
                    &node,
                    &rhs,
                )?;
            } else if node.kind() == K::UseDeclaration {
                match super::declarations::glob(&node)?.as_str() {
                    "std::control::junction" => standard_junction = true,
                    "std::control::nondet" => standard_nondet = true,
                    "std::data::fold" => standard_fold = true,
                    "std::list" => standard_index = true,
                    "std::num" => standard_num = true,
                    "std::core::cmp" => standard_cmp = true,
                    "std::testing" => standard_testing = true,
                    "std::control::flow" => standard_flow = true,
                    _ => exports.declare(&node)?,
                }
            } else if node.kind() == K::EnumDeclaration {
                exports.declare_script_enum(&node)?;
            } else {
                exports.declare(&node)?;
            }
        }
        let mut hash = DefaultHasher::new();
        text.hash(&mut hash);
        let mut headers = vec![(
            SyntaxDependencySlot::from_index(0).unwrap(),
            header.as_ref(),
        )];
        let mut sources = vec![SyntaxDependencyProvenance::new(
            "prelude".into(),
            SourceRevision::UNTRACKED,
        )];
        let mut testing = None;
        let testing_header;
        if standard_testing {
            let source: Arc<str> = TESTING.into();
            testing_header = Arc::new(scan_header(source.clone()));
            let imported = SyntaxEnvironment::from_imported_headers(
                SyntaxEnvironmentKey::from_fingerprint(hash.finish()),
                headers.iter().copied(),
                sources.clone().into(),
            )
            .map_err(|_| unsupported(&root))?;
            TESTING.hash(&mut hash);
            let module = parse(source, testing_header.clone(), Arc::new(imported))?.root;
            for op in module.children().filter(|n| n.kind() == K::OperatorHeader) {
                let rhs = op.next_sibling().ok_or_else(|| unsupported(&op))?;
                operators::load(
                    &mut infix,
                    &mut prefixes,
                    &mut not,
                    &mut projections,
                    &mut lazy,
                    &op,
                    &rhs,
                )?;
            }
            testing = Some(module.green().into_owned());
            headers.push((
                SyntaxDependencySlot::from_index(1).unwrap(),
                testing_header.as_ref(),
            ));
            sources.push(SyntaxDependencyProvenance::new(
                "std::testing".into(),
                SourceRevision::UNTRACKED,
            ));
        }
        let syntax = SyntaxEnvironment::from_imported_headers(
            SyntaxEnvironmentKey::from_fingerprint(hash.finish()),
            headers,
            sources.into(),
        )
        .map_err(|_| unsupported(&root))?;
        Ok(Self {
            render_site: None,
            standard_entry: false,
            escapes: Arc::new(Escapes::resolve(&exports, prefixes)?),
            exports: Arc::new(exports),
            standard_junction,
            standard_nondet,
            standard_fold,
            standard_index,
            standard_num,
            standard_cmp,
            standard_flow,
            testing,
            lazy: Arc::new(lazy),
            modules: Arc::default(),
            infix: Arc::new(infix),
            projections: Arc::new(projections),
            not: Arc::new(not),
            syntax: Arc::new(syntax),
        })
    }

    pub(super) fn parse(&self, text: Arc<str>) -> Result<super::Node, Diagnostic> {
        Ok(self.surface(text)?.root)
    }

    pub(super) fn surface(&self, text: Arc<str>) -> Result<super::surface::Surface, Diagnostic> {
        let header = Arc::new(scan_header(text.clone()));
        let surface = parse(text, header, self.syntax.clone())?;
        super::binders::exports(&surface.root)?;
        Ok(surface)
    }

    pub(super) fn num_contract(&self) -> Result<(), Diagnostic> {
        if self.modules.num_contract.get().is_none() {
            let root = self.bundled(Module::Num)?;
            super::script::operator_contract(&root, false)?;
            self.modules.num_contract.get_or_init(|| ());
        }
        Ok(())
    }

    pub(super) fn cmp_contract(&self) -> Result<(), Diagnostic> {
        if self.modules.cmp_contract.get().is_none() {
            let root = self.parse(include_str!("../../../../../../lib/std/core/cmp.yu").into())?;
            super::script::operator_contract(&root, true)?;
            self.modules.cmp_contract.get_or_init(|| ());
        }
        Ok(())
    }

    pub(super) fn fold_contract(&self) -> Result<(), Diagnostic> {
        if self.modules.fold_contract.get().is_none() {
            let root = self.bundled(Module::Fold)?;
            let defaults = super::script::fold_contract(&root)?;
            self.modules.fold_contract.get_or_init(|| defaults);
        }
        Ok(())
    }

    pub(super) fn fold_defaults(&self) -> impl Iterator<Item = &str> {
        self.modules
            .fold_contract
            .get()
            .into_iter()
            .flat_map(|m| m.keys().map(String::as_str))
    }

    pub(super) fn fold_default(&self, name: &str) -> Option<&str> {
        self.modules
            .fold_contract
            .get()?
            .get(name)
            .map(String::as_str)
    }

    pub(super) fn bundled(&self, module: Module) -> Result<super::Node, Diagnostic> {
        let (cache, source) = match module {
            Module::Manuscript => (
                &self.modules.manuscript,
                include_str!("../../../../../../lib/std/yumark.yu"),
            ),
            Module::References => (
                &self.modules.references,
                include_str!("../../../../../../lib/std/yumark/references.yu"),
            ),
            Module::Chapters => (
                &self.modules.chapters,
                include_str!("../../../../../../lib/std/yumark/chapters.yu"),
            ),
            Module::Headers(h) => (&self.modules.headers[h as usize], h.source()),
            Module::Resource => (
                &self.modules.resource,
                include_str!("../../../../../../lib/std/yumark/resource.yu"),
            ),
            Module::Layout => (
                &self.modules.layout,
                include_str!("../../../../../../lib/std/yumark/layout.yu"),
            ),
            Module::FloatRows => (
                &self.modules.float_rows,
                include_str!("../../../../../../lib/std/io/float_rows.yu"),
            ),
            Module::Args => (
                &self.modules.args,
                include_str!("../../../../../../lib/std/io/args.yu"),
            ),
            Module::Console => (
                &self.modules.console,
                include_str!("../../../../../../lib/std/io/console.yu"),
            ),
            Module::Format => (
                &self.modules.format,
                include_str!("../../../../../../lib/std/core/fmt.yu"),
            ),
            Module::Junction => (
                &self.modules.junction,
                include_str!("../../../../../../lib/std/control/junction.yu"),
            ),
            Module::Nondet => (
                &self.modules.nondet,
                include_str!("../../../../../../lib/std/control/nondet.yu"),
            ),
            Module::Num => (
                &self.modules.num,
                include_str!("../../../../../../lib/std/num.yu"),
            ),
            Module::Fold => (
                &self.modules.fold,
                include_str!("../../../../../../lib/std/data/fold.yu"),
            ),
            Module::Flow => (
                &self.modules.flow,
                include_str!("../../../../../../lib/std/control/flow.yu"),
            ),
            Module::Parse => (
                &self.modules.parse,
                include_str!("../../../../../../lib/std/text/parse.yu"),
            ),
            Module::Strings => (
                &self.modules.strings,
                include_str!("../../../../../../lib/std/text/str.yu"),
            ),
            Module::Range => (
                &self.modules.range,
                include_str!("../../../../../../lib/std/data/range.yu"),
            ),
            Module::Opt => (
                &self.modules.opt,
                include_str!("../../../../../../lib/std/data/opt.yu"),
            ),
            Module::File => (
                &self.modules.file,
                include_str!("../../../../../../lib/std/io/file.yu"),
            ),
            Module::Net => (
                &self.modules.net,
                include_str!("../../../../../../lib/std/io/net.yu"),
            ),
            Module::Time => (
                &self.modules.time,
                include_str!("../../../../../../lib/std/time.yu"),
            ),
            Module::Int => (
                &self.modules.int,
                include_str!("../../../../../../lib/std/int.yu"),
            ),
            Module::List => (
                &self.modules.list,
                include_str!("../../../../../../lib/std/data/list.yu"),
            ),
            Module::Result => (
                &self.modules.result,
                include_str!("../../../../../../lib/std/data/result.yu"),
            ),
            Module::Bytes => (
                &self.modules.bytes,
                include_str!("../../../../../../lib/std/text/bytes.yu"),
            ),
            Module::Path => (
                &self.modules.path,
                include_str!("../../../../../../lib/std/text/path.yu"),
            ),
            Module::Config => (
                &self.modules.config,
                include_str!("../../../../../../lib/std/text/config.yu"),
            ),
        };
        if let Some(green) = cache.get() {
            return Ok(super::Node::new_root(green.clone()));
        }
        let root = self.parse(source.into())?;
        cache.get_or_init(|| root.green().into_owned());
        Ok(root)
    }

    pub(super) fn is_negation(&self, spelling: &str) -> bool {
        !self.escapes.operations.contains_key(spelling)
            && !self.not.contains(spelling)
            && !self.lazy.prefix(spelling)
            && !self.projections.contains_key(spelling)
            && self
                .syntax
                .operators()
                .definition(spelling)
                .is_some_and(|d| d.declaration_site(OperatorFixity::Prefix).is_some())
    }

    /// Resolve a callback field and substitute just the receiver parameters.
    pub fn field(&self, owner: &str, label: &str, args: &[Argument]) -> Result<Field, FieldError> {
        self.exports
            .structures
            .get(owner)
            .ok_or(FieldError::UnknownOwner)?
            .field(label, args)
    }

    pub fn compile(&self, text: Arc<str>) -> Result<Checked, Diagnostic> {
        entry(self.parse(text)?, Scope::child(self.exports.clone()))
    }
}

/// The host supplies one non-returning call of type str -> never.
/// Its message is part of the Yulang body, not chosen by the optimizer.
pub(super) fn abort_message(expr: &super::Node) -> Result<Arc<str>, Diagnostic> {
    let parts = super::message::parse::<()>(expr, Err).map_err(|n| unsupported(&n))?;
    match parts.as_slice() {
        [] => Ok(Arc::from("")),
        [super::message::Part::Text(text)] => Ok(text.clone()),
        _ => Err(unsupported(expr)),
    }
}

/// A prefix becomes an exit only when its declaration points to a
/// non-resuming operation and the exported handler returns that payload.
#[derive(Default)]
pub(super) struct Escapes {
    pub owners: HashMap<u64, String>,
    pub operations: HashMap<String, crate::effect::Mark>,
    pub handlers: HashMap<String, crate::effect::Mark>,
}

impl Escapes {
    fn resolve(
        scope: &Scope,
        paths: Vec<(String, super::Node, super::Node)>,
    ) -> Result<Self, Diagnostic> {
        use super::{acts::Ty, identifier};
        use crate::effect::fold::{Arm, Source};
        let mut names = Self::default();
        for (op, owner, method) in paths {
            let owner_name = identifier(&owner)?;
            let family = scope
                .acts
                .get(&owner_name)
                .ok_or_else(|| unsupported(&owner))?;
            let action = family
                .operations
                .get(&identifier(&method)?)
                .ok_or_else(|| unsupported(&method))?;
            if action.input != Ty::Param || action.output != Ty::Never {
                return Err(unsupported(&method));
            }
            names.owners.insert(action.mark.parent, owner_name);
            names.operations.insert(op, action.mark.clone());
            for (name, handler) in &family.handlers {
                if !handler.has_state
                    && handler.arms.len() == 1
                    && handler.arms.get(&action.mark) == Some(&Arm::Finish(Source::Arg))
                {
                    let mark = names
                        .handlers
                        .entry(name.clone())
                        .or_insert_with(|| action.mark.clone());
                    if *mark != action.mark {
                        return Err(super::error(&owner, super::Cause::Ambiguous(name.clone())));
                    }
                }
            }
        }
        Ok(names)
    }
}
