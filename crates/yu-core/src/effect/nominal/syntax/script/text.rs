//! Bundled standard modules use the same specialization, call conventions
//! and projection rules as script definitions. Keep their qualified keys
//! separate from local names and load each module only on demand.
use super::super::{
    modules::{NameFilter, NameMap},
    prelude::Module,
};
use super::*;
use crate::recursive::branch::primitive::{Call, Op as Primitive};

#[derive(Default)]
pub(super) struct Modules {
    pub imports: super::super::modules::Imports,
    pub(super) loaded: HashMap<&'static str, Node>,
    local_groups: Vec<&'static str>,
    enum_scopes: HashMap<&'static str, super::super::declarations::Scope>,
    linked_enums: HashMap<Node, super::super::declarations::Scope>,
    console: Option<ConsoleScope>,
    member_names: NameFilter,
    private: HashMap<&'static str, HashMap<String, Data>>,
    exports: HashMap<&'static str, HashMap<String, Data>>,
    structures: NameMap<(Node, bool)>,
    private_layouts: HashMap<Node, Arc<Vec<String>>>,
    local_layouts: NameMap<Vec<(Node, String)>>,
}

// Function interfaces outlive their syntax trees. Retain only the
// private nominal identities visible at the definition of a read.
#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct FieldScope(Option<Arc<Vec<String>>>);

// A module can share a large private layout across all its reads.
// Hash only its size. The bounded read table compares the full key.
impl std::hash::Hash for FieldScope {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.0.as_ref().map(|names| names.len()).hash(state);
    }
}

impl FieldScope {
    #[cfg(test)]
    pub(super) fn for_test(names: &[&str]) -> Self {
        Self(Some(Arc::new(
            names.iter().map(|s| s.to_string()).collect(),
        )))
    }

    // Every occurrence of a repeated read must see the declaration.
    // Combining two copies of a helper must not double its interface.
    pub(super) fn intersect(&mut self, other: &Self) {
        let Some(left) = self.0.as_mut() else { return };
        let Some(right) = &other.0 else {
            self.0 = None;
            return;
        };
        if !Arc::ptr_eq(left, right) {
            Arc::make_mut(left).retain(|key| right.contains(key));
        }
    }

    pub(super) fn permits(&self, owner: &str) -> bool {
        self.0
            .as_ref()
            .is_some_and(|names| names.iter().any(|k| k == owner))
    }
}

#[derive(Clone)]
struct ConsoleScope {
    sources: [Node; 2],
}

impl Modules {
    pub(super) fn local_library_field(&self, shapes: &Shapes, name: &str, site: &Node) -> bool {
        self.structures.iter().any(|(owner, (root, public))| {
            !public
                && shapes
                    .get(owner)
                    .is_some_and(|s| s.ordered.iter().any(|(n, _)| n == name))
                && site.ancestors().last().as_ref() == Some(root)
        })
    }

    // Resolve only constructors opened by the bundled module itself.
    // Inherited prelude names have their usual unqualified lowering.
    pub(super) fn opened_family<'a>(
        &'a self,
        module: &str,
        site: &Node,
        name: &str,
    ) -> Check<Option<&'a str>> {
        let Some(scope) = self.enum_scopes.get(module) else {
            return Ok(None);
        };
        if !scope.opens_constructor(name) {
            return Ok(None);
        }
        let key = scope
            .resolve(site, None)?
            .ok_or_else(|| unsupported(site))?;
        Ok(Some(scope.enum_name(key.owner)))
    }

    // Imported bodies retain their defining type environment. In
    // particular a caller's enum glob cannot capture a library pattern.
    pub(super) fn types_at<'a>(
        &'a self,
        site: &Node,
        local: &'a super::super::declarations::Scope,
        prelude: &'a super::super::declarations::Scope,
    ) -> &'a super::super::declarations::Scope {
        if !self.loaded.is_empty()
            && let Some(root) = site.ancestors().last()
            && let Some((path, _)) = self.loaded.iter().find(|(_, n)| **n == root)
        {
            self.enum_scopes.get(path).unwrap_or(prelude)
        } else if !self.linked_enums.is_empty() {
            site.ancestors()
                .find_map(|n| self.linked_enums.get(&n))
                .unwrap_or(local)
        } else {
            local
        }
    }

    pub(super) fn opens_linked_constructors(&self) -> bool {
        self.linked_enums
            .values()
            .any(|scope| scope.opens_constructors())
    }

    // The standard prefix only exports console and control names.
    // Imports, private declarations and host modules belong to one image.
    pub(super) fn standard_exports(&self) -> Self {
        Self {
            exports: self.exports.clone(),
            console: self.console.clone(),
            member_names: self.member_names.clone(),
            ..Self::default()
        }
    }

    pub(super) fn publish(&mut self, path: &'static str, name: String, value: Data) {
        self.member_names.include(&name);
        self.exports.entry(path).or_default().insert(name, value);
    }

    pub(super) fn imported(&self, key: &str) -> Option<&Data> {
        let (path, name) = key.rsplit_once("::")?;
        self.qualified(path, name)
    }

    pub(super) fn qualified(&self, path: &str, name: &str) -> Option<&Data> {
        let owner = Module::values(path).map_or(path, |(key, _)| key);
        self.exports.get(owner)?.get(name)
    }

    pub(super) fn import_console(&mut self, console: Node, fmt: Node, globals: &Env) {
        for name in globals.names.keys() {
            self.member_names.include(name);
        }
        self.exports.insert(CONSOLE, globals.names.to_fields());
        self.console = Some(ConsoleScope {
            sources: [console, fmt],
        });
    }

    fn console_source(&self, root: &Node) -> bool {
        self.console
            .as_ref()
            .is_some_and(|c| c.sources.contains(root))
    }

    pub(super) fn in_console(&self, site: &Node) -> bool {
        self.console.is_some()
            && site
                .ancestors()
                .last()
                .is_some_and(|root| self.console_source(&root))
    }

    #[cfg(test)]
    pub(super) fn console_value(&self, name: &str, site: &Node) -> Option<&Data> {
        if !self.in_console(site) {
            return None;
        }
        self.qualified(CONSOLE, name)
    }

    pub(super) fn local(&self, name: &str, site: &Node) -> Option<&Data> {
        // No source root can supply a spelling absent from all installed
        // members. A possible match must still belong to this exact root.
        if !self.member_names.may_contain(name) {
            return None;
        }
        let root = site.ancestors().last()?;
        if self.console_source(&root)
            && let Some(value) = self.qualified(CONSOLE, name)
        {
            return Some(value);
        }
        let (&path, _) = self.loaded.iter().find(|(_, node)| **node == root)?;
        self.member(path, name)
    }

    pub(super) fn member(&self, path: &str, name: &str) -> Option<&Data> {
        self.private
            .get(path)
            .and_then(|m| m.get(name))
            .or_else(|| self.qualified(path, name))
    }

    pub(super) fn private_function(
        &mut self,
        path: &'static str,
        module: Node,
        name: String,
        value: Data,
    ) {
        self.loaded.entry(path).or_insert(module);
        self.insert_private(path, name, value);
    }

    fn insert_private(&mut self, path: &'static str, name: String, value: Data) {
        self.member_names.include(&name);
        self.private.entry(path).or_default().insert(name, value);
    }

    // Return only the source declaration in this exact checked module.
    // No alias to a different owner can introduce its lexical environment.
    pub(super) fn binding_source(&self, path: &str, name: &str) -> Option<Node> {
        let root = self.loaded.get(path)?;
        let body = &self.member(path, name)?.row_definition()?.body;
        let item = body.parent()?.parent()?;
        (item.kind() == K::BindingStatement && item.parent().as_ref() == Some(root)).then_some(item)
    }

    pub(super) fn field_scope(&self, site: &Node) -> FieldScope {
        FieldScope(if self.private_layouts.is_empty() {
            None
        } else {
            site.ancestors()
                .last()
                .and_then(|root| self.private_layouts.get(&root).cloned())
        })
    }

    pub(super) fn private_layout(&mut self, name: String, module: Node) {
        self.register_layout(name, module, false);
    }

    pub(super) fn public_layout(&self, owner: &str) -> bool {
        self.structures
            .get(owner)
            .is_none_or(|(_, is_public)| *is_public)
    }

    pub(super) fn has_structure(&self, owner: &str) -> bool {
        self.structures.contains_key(owner)
    }

    pub fn defining_scope(&self, owner: &str, site: &Node) -> bool {
        self.structures
            .get(owner)
            .is_none_or(|(root, _)| site.ancestors().last().as_ref() == Some(root))
    }

    pub fn visible(&self, owner: &str, site: &Node) -> bool {
        self.structures
            .get(owner)
            .is_none_or(|(root, public)| *public || site.ancestors().last().as_ref() == Some(root))
    }

    pub fn annotation<'a>(&'a self, name: &'a str, ty: &Node) -> &'a str {
        self.local_structure(name, ty).unwrap_or(name)
    }

    fn register_layout(&mut self, key: String, module: Node, public: bool) {
        let local = key.rsplit("::").next().unwrap_or(&key);
        self.local_layouts
            .entry(local.to_owned())
            .or_default()
            .push((module.clone(), key.clone()));
        if !public {
            Arc::make_mut(self.private_layouts.entry(module.clone()).or_default())
                .push(key.clone());
        }
        self.structures.insert(key, (module, public));
    }

    // Flat scripts use the same import table as functions. Install
    // aliases in the caller's root only, after local declarations are
    // known. Loading a dependency alone must not open its constructors.
    pub(super) fn open_layouts<'a>(
        &mut self,
        root: &Node,
        declared: impl Fn(&str) -> Option<&'a Node>,
    ) -> Check<()> {
        if self.structures.is_empty() {
            return Ok(());
        }
        for name in self.imports.spellings() {
            let Ok(Some(key)) = self.imports.lookup(name, root) else {
                continue;
            };
            if !self.structures.get(key).is_some_and(|(_, public)| *public) {
                continue;
            }
            if let Some(site) = declared(name) {
                if self.imports.conflicts(name) {
                    return Err(error(site, Cause::Duplicate(name.into())));
                }
                continue;
            }
            self.local_layouts
                .entry(name.to_owned())
                .or_default()
                .push((root.clone(), key.to_owned()));
        }
        Ok(())
    }

    // Most value names are not constructors. Reach the root only for
    // a candidate spelling, then distinguish aliases by module identity.
    fn local_structure(&self, name: &str, site: &Node) -> Option<&str> {
        let candidates = self.local_layouts.get(name)?;
        let source = site.ancestors().last()?;
        candidates
            .iter()
            .find(|(scope, _)| *scope == source)
            .map(|(_, key)| key.as_str())
    }

    // A bare word exported as a type by a loaded standard module may
    // still need import elaboration. A value export alone is not a type.
    pub(super) fn may_export_annotation(&self, name: &str) -> bool {
        self.loaded.values().any(|source| {
            source.children().any(|declaration| {
                matches!(
                    declaration.kind(),
                    K::EnumDeclaration
                        | K::ErrorDeclaration
                        | K::StructDeclaration
                        | K::TypeDeclaration
                ) && tokens(&declaration).any(|t| t.kind() == K::PubKw)
                    && identifier(&declaration).as_deref() == Ok(name)
            })
        })
    }
}

pub(super) const CONSOLE: &str = "std::io::console";
pub(super) const FLOATS: &str = "std::float";
pub(super) const STRINGS: &str = "std::text::str";
pub(super) const LIST: &str = "std::data::list";
pub(super) const RESULT: &str = "std::data::result";

// These declarations cross both the standard interface cache and
// the VM boundary. An importing driver's layout indices are local.
pub(super) const CHAR: &str = "std::text::str::char";
pub(super) const BYTES: &str = "std::text::bytes::bytes";
pub(super) const STR_REF: &str = "ref";
pub(super) const REF_LINES: &str = "std::text::str::ref_lines";
pub(super) const LINES: &str = "std::text::str::lines";
pub(super) const PATH: &str = "std::text::path::path";

pub(super) fn character(value: Data) -> Data {
    Data::Record(
        Some(CHAR.into()),
        Rc::new(Fields::from([("text".to_owned(), value)])),
    )
}

pub(super) fn opaque(name: &str) -> Option<&'static str> {
    [BYTES, PATH, LINES, CHAR]
        .into_iter()
        .find(|&key| key == name)
}

// Infer the actual Yulang wrappers in the defining environment. Only
// schemes and portable layout dependencies cross images. A missing
// scheme still reserves its method name on a known receiver, so that
// it cannot become a record constraint.
mod interfaces;
pub(in super::super) use interfaces::Interfaces;
pub(super) use interfaces::Lookup;

type ColumnSite = rowan::ast::SyntaxNodePtr<yu_syntax::YulangLanguage>;

pub(in super::super) struct Interface {
    pub(super) functions: HashMap<String, Arc<Scheme>>,
    pub(super) methods: HashMap<String, Option<Arc<Scheme>>>,
    // Kind and range in the same immutable source, never a rowan
    // cursor or a solved product owned by another driver.
    columns: Box<[(ColumnSite, rows::PortableColumns)]>,
}

impl Prelude {
    // Both source drivers see the prelude. Additional imports belong
    // to a single input and must never affect cached interfaces.
    pub(super) fn open_roles(
        &self,
        d: &mut Driver<'_>,
        imports: impl Fn(&str) -> bool,
    ) -> Check<()> {
        if self.standard_cmp || imports("std::core::cmp") {
            self.cmp_contract()?;
            d.attached
                .open_cmp(self.option_tags().map(|[just, _]| just.owner));
        }
        if self.standard_num || imports("std::num") {
            self.num_contract()?;
            d.attached.open_num();
        }
        if self.standard_fold || imports("std::data::fold") {
            self.fold_contract()?;
            d.attached.open_fold();
        }
        Ok(())
    }
}

impl Driver<'_> {
    fn infer_interface(&mut self, path: &'static str, owner: &str) -> Check<Interface> {
        self.load_library(path)?;
        // Defer private projections only while checking the module.
        // Importing it must not reserve field names in the caller.
        let local = |ty: &str| {
            ty == owner
                || (owner == "str" && ty == STR_REF)
                || ty
                    .rsplit_once("::")
                    .is_some_and(|(module, _)| module == path)
        };
        for (_, shape) in self.shapes.iter().filter(|(ty, _)| local(ty)) {
            self.attached
                .projected_fields
                .extend(shape.ordered.iter().map(|(name, _)| name.clone()));
        }
        let mut group = self
            .bundled
            .exports
            .entry(path)
            .or_default()
            .values()
            .filter_map(Data::row_definition)
            .chain(
                self.methods
                    .iter()
                    .filter(|((ty, _), _)| local(ty))
                    .map(|(_, f)| f),
            )
            .cloned()
            .collect::<Vec<_>>();
        group.sort_by_key(|f| f.body.text_range().start());
        self.infer_rows(&mut group)?;
        let functions = self.bundled.exports[path]
            .iter()
            .filter_map(|(name, v)| {
                Some((name.clone(), v.row_definition()?.inferred.get()?.clone()))
            })
            .collect();
        let columns = self
            .decisions
            .column_plans
            .iter()
            .filter_map(|(node, plan)| {
                let column = plan.portable()?;
                (node.ancestors().last().as_ref() == Some(&self.bundled.loaded[path]))
                    .then(|| (ColumnSite::new(node), column))
            })
            .collect();
        Ok(Interface {
            functions,
            methods: self.interface_methods(owner),
            columns,
        })
    }

    fn interface_methods(&self, owner: &str) -> HashMap<String, Option<Arc<Scheme>>> {
        self.methods
            .iter()
            .filter(|((ty, _), _)| *ty == owner)
            .map(|((_, name), f)| (name.clone(), f.inferred.get().cloned()))
            .collect()
    }

    pub(super) fn types_at(&self, site: &Node) -> &super::super::declarations::Scope {
        self.bundled.types_at(site, &self.types, &self.lib.exports)
    }

    // A glob on an enum exports constructors, not the surrounding module.
    // Look up a previously imported name in the same table as a qualified one.
    pub(super) fn open_enum(&mut self, site: &Node) -> Check<bool> {
        let Ok(name) = super::super::declarations::glob(site) else {
            return Ok(false);
        };
        if let Some((path, _)) = name.rsplit_once("::") {
            self.load_library(path)?;
        }
        let owner = match self.types.owner(&name) {
            Some(owner) => owner,
            None => {
                let Some(owner) = self
                    .bundled
                    .imports
                    .lookup(&name, site)?
                    .and_then(|key| self.types.owner(key))
                else {
                    return Ok(false);
                };
                owner
            }
        };
        self.types.open_enum(owner);
        if let Some(capture) = &mut self.cps
            && !name.contains("::")
            && name == self.types.enum_name(owner)
        {
            capture.open_enum(site, name);
        }
        Ok(true)
    }

    // Delay short names until local declarations are known. A local
    // definition takes priority over a glob (§2.4).
    pub(super) fn import_enum_names(&mut self, site: &Node) -> Check<()> {
        if self.bundled.enum_scopes.is_empty() {
            return Ok(());
        }
        let imports = &self.bundled.imports;
        for name in imports.spellings() {
            let Ok(Some(key)) = imports.lookup(name, site) else {
                continue;
            };
            let Some(owner) = self.types.owner(key) else {
                continue;
            };
            if self.types.declared_type(name) {
                if imports.conflicts(name) && self.types.owner(name) != Some(owner) {
                    return Err(error(site, Cause::Duplicate(name.to_owned())));
                }
            } else {
                self.types.import_enum_name(name, owner);
            }
        }
        Ok(())
    }

    pub(super) fn import_linked_enums(&mut self, link: &super::super::modules::Link) -> Check<()> {
        if link.declares_enums() || !self.bundled.enum_scopes.is_empty() {
            self.bundled.linked_enums = link.enum_scopes(&self.types)?;
        }
        Ok(())
    }

    pub(super) fn load_library(&mut self, path: &str) -> Check<()> {
        if let Some((key, module)) = Module::values(path) {
            match module {
                Module::Console => (),
                Module::Junction => self.load_junction()?,
                Module::Nondet if self.bundled.exports.contains_key(key) => (),
                Module::Nondet => self.load_nondet()?,
                _ => self.load_module(key, module)?,
            }
        }
        Ok(())
    }

    fn load_module(&mut self, path: &'static str, module: Module) -> Check<()> {
        if self.bundled.loaded.contains_key(path) {
            return Ok(());
        }
        // Installation can itself load dependencies. Resume a running
        // initializer with empty tables only after all declarations are in.
        let active = self.annotations.suspend();
        let result = match module {
            Module::Parse => self.load_parse(false),
            _ => self.install_module(path, module),
        };
        self.annotations.active = active;
        result
    }

    fn install_module(&mut self, path: &'static str, module: Module) -> Check<()> {
        let files = matches!(module, Module::File);
        let net = matches!(module, Module::Net);
        let config = matches!(module, Module::Config);
        let root = self.lib.bundled(module)?;
        let interface = self.interfaces.as_ref().and_then(|all| all.get(path));
        if let Some(exports) = interface {
            for (site, plan) in &exports.columns {
                if let Some(node) = site.try_to_node(&root) {
                    self.decisions.column_plans.insert(node, plan.bind());
                }
            }
        }
        self.bundled.loaded.insert(path, root.clone());
        let mut scope = super::super::declarations::Scope::default();
        if matches!(module, Module::OrderedSet) {
            self.load_library("std::data::map")?;
            self.load_library(LIST)?;
        }
        if config {
            self.load_library("std::io::file")?;
            self.bundled.local_groups.push(path);
        }
        if files || net || matches!(module, Module::Process | Module::Http) {
            self.load_library("std::text::bytes")?;
        }
        if matches!(module, Module::Http) {
            self.load_library(STRINGS)?;
        }
        if files {
            self.load_library("std::text::path")?;
            self.load_library("std::time")?;
            scope.path_layout = Some(
                self.attached
                    .layouts
                    .get(PATH)
                    .ok_or_else(|| unsupported(&root))?
                    .id,
            );
        }
        for item in root.children() {
            match item.kind() {
                K::EnumDeclaration => {
                    let local = self.bundled.enum_scopes.entry(path).or_insert_with(|| {
                        super::super::declarations::Scope::child(self.lib.exports.clone())
                    });
                    self.types.bundled_enum(local, path, &item)?;
                    let name = identifier(&item)?;
                    let key = format!("{path}::{name}");
                    let owner = local.owner(&name).ok_or_else(|| unsupported(&item))?;
                    if key != super::super::declarations::Scope::VIEW {
                        self.declare_products(owner, &key, &item)?;
                    }
                    if self.types.layout(owner).0 == 0 && !self.bundled.local_groups.contains(&path)
                    {
                        self.bundled.local_groups.push(path);
                    }
                }
                K::UseDeclaration => {
                    let local = self
                        .bundled
                        .enum_scopes
                        .get_mut(path)
                        .ok_or_else(|| unsupported(&item))?;
                    local.declare(&item)?;
                }
                K::ErrorDeclaration => {
                    self.effects.catalog.error_decl(
                        &item,
                        &scope,
                        self.lib.exports.acts.len(),
                        format!("{path}::{}", identifier(&item)?),
                        None,
                    )?;
                }
                K::BindingStatement => {
                    let (name, value) = self.binding(&mut Env::default(), &item, None)?;
                    if !exports::public(&item) {
                        self.bundled.insert_private(path, name, value);
                        continue;
                    }
                    if let Some(ty) = interface.and_then(|ts| ts.functions.get(&name))
                        && let Some(f) = value.row_definition()
                    {
                        let _ = f.inferred.set(ty.clone());
                    }
                    self.bundled.publish(path, name, value);
                }
                K::TypeDeclaration => {
                    let ty = identifier(&item)?;
                    let mut children = item.children().peekable();
                    if let Some(params) =
                        children.next_if(|x| x.kind() == K::DeclarationTypeParameterList)
                    {
                        super::super::declarations::parameters(&params)?;
                    }
                    let companion = children
                        .next()
                        .filter(|x| {
                            x.kind() == K::DeclarationCompanion && children.next().is_none()
                        })
                        .ok_or_else(|| unsupported(&item))?;
                    let block = single(&companion)?;
                    let mut members = block
                        .children()
                        .filter(|n| n.kind() == K::Statement)
                        .peekable();
                    if let Some(first) = members.next_if(|stmt| {
                        stmt.first_child()
                            .is_some_and(|n| n.kind() == K::StructDeclaration)
                    }) {
                        let inner = one(&first, K::StructDeclaration)?;
                        if identifier(&inner)? != "self" {
                            return Err(unsupported(&inner));
                        }
                        if !inner
                            .children()
                            .any(|n| n.kind() == K::DeclarationTypeParameterList)
                        {
                            self.bundled_structure(path, &root, &item, false)?;
                            continue;
                        }
                        // A parameter declared on the private representation
                        // itself remains local to that representation.
                        let key = format!("{path}::{ty}");
                        self.structure(&inner, key.clone(), None)?;
                        self.bundled
                            .register_layout(key.clone(), root.clone(), false);
                        for stmt in members {
                            self.method(&one(&stmt, K::BindingStatement)?, &key, None)?;
                        }
                        continue;
                    }
                    for stmt in members {
                        self.method(&one(&stmt, K::BindingStatement)?, &ty, None)?;
                    }
                }
                K::ActDeclaration => {
                    self.effects.catalog.library_act(
                        &item,
                        &scope,
                        self.lib.exports.acts.len(),
                        path,
                        &self.attached,
                    )?;
                    if net
                        && identifier(&item.first_child().ok_or_else(|| unsupported(&item))?)?
                            == "server"
                    {
                        self.prepare_net(&item)?;
                    }
                    if !self.bundled.local_groups.contains(&path) {
                        self.bundled.local_groups.push(path);
                    }
                    if files {
                        self.prepare_file(&item)?;
                    }
                    if matches!(module, Module::Process | Module::Env | Module::Http) {
                        self.prepare_system(path, &item)?;
                    }
                }
                K::StructDeclaration => {
                    let public = tokens(&item).any(|t| t.kind() == K::PubKw);
                    self.bundled_structure(path, &root, &item, public)?;
                }
                _ => return Err(unsupported(&item)),
            }
        }
        Ok(())
    }

    // Use the outer declaration for type parameters and instance
    // bodies. A private "struct self" supplies just the field layout.
    pub(super) fn bundled_structure(
        &mut self,
        path: &'static str,
        root: &Node,
        item: &Node,
        public: bool,
    ) -> Check<()> {
        let key = format!("{path}::{}", identifier(item)?);
        let before = self.attached.fold_bodies.len();
        self.structure(item, key.clone(), None)?;
        if self.attached.fold_bodies.len() != before {
            if !self.bundled.local_groups.contains(&path) {
                self.bundled.local_groups.push(path);
            }
            if self.lib.standard_flow && self.loops.is_none() {
                self.load_flow()?;
            }
        }
        if item.kind() == K::StructDeclaration {
            self.attached
                .projected_fields
                .extend(self.shapes[&key].ordered.iter().map(|(n, _)| n.clone()));
        }
        self.bundled.register_layout(key, root.clone(), public);
        Ok(())
    }

    // Host operations and nominal layouts depend on declarations in
    // this image. Infer these groups after collecting local acts.
    pub(super) fn infer_local_libraries(&mut self, fixed_prefix: bool) -> Check<()> {
        let schemes = self.lib.schemes();
        for path in self.bundled.local_groups.clone() {
            let root = &self.bundled.loaded[path];
            let mut group = self
                .bundled
                .exports
                .get(path)
                .into_iter()
                .chain(self.bundled.private.get(path))
                .flat_map(|entries| entries.values().filter_map(Data::row_definition))
                .chain(self.methods.iter().filter_map(|((ty, _), method)| {
                    let (source, _) = self.bundled.structures.get(ty)?;
                    (source == root).then_some(method)
                }))
                .cloned()
                .collect::<Vec<_>>();
            group.sort_by_key(|f| f.body.text_range().start());
            let cache = match (fixed_prefix, self.bundled.local_groups.as_slice(), path) {
                (true, ["std::time"], "std::time") => Some(&schemes.time),
                // Config is registered after file. The two dependency
                // modules have the same declaration prefix in either case.
                (
                    true,
                    ["std::time", "std::io::file"]
                    | ["std::time", "std::io::file", "std::text::config"],
                    _,
                ) => match path {
                    "std::time" => Some(&schemes.time_after_path),
                    "std::io::file" => Some(&schemes.file),
                    "std::text::config" => Some(&schemes.config),
                    _ => None,
                },
                _ => None,
            };
            self.infer_library(&group, cache)?;
        }
        Ok(())
    }

    // Only the defining module can project a private representation.
    // Elsewhere the fast path must still reject access to e.g. bytes.data.
    pub(super) fn local_library_field(&self, name: &str, site: &Node) -> bool {
        self.bundled.local_library_field(&self.shapes, name, site)
    }

    // A bundled module may use a private constructor by its local
    // spelling. Its layout has a module-qualified key even if the
    // importing script has a different structure with the same name.
    pub(super) fn local_constructor(
        &self,
        position: Option<usize>,
        name: &str,
        site: &Node,
    ) -> Check<Option<&str>> {
        if let Some(owner) = self.bundled.local_structure(name, site)
            && owner != name
        {
            return Ok(Some(owner));
        }
        match self.link {
            Some(link) => link.local_structure(position, name, site),
            None => Ok(None),
        }
    }

    pub(super) fn library_structure(&self, owner: &str, name: &str, site: &Node) -> Option<String> {
        if self.bundled.structures.is_empty() {
            return None;
        }
        let key = format!("{owner}::{name}");
        (self.bundled.structures.contains_key(&key) && self.bundled.visible(&key, site))
            .then_some(key)
    }

    pub(super) fn companion<'a>(&mut self, value: &'a Data) -> Check<Option<&'a str>> {
        if self.lib.standard_entry {
            if matches!(value, Data::Sequence(_) | Data::Columns(_)) {
                self.load_library(LIST)?;
                return Ok(Some("list"));
            }
            if self.matches_type(value, "opt") {
                self.load_library("std::data::opt")?;
                return Ok(Some("opt"));
            }
            if !matches!(value, Data::Symbol(_, None)) && self.matches_type(value, "result") {
                self.load_library(RESULT)?;
                return Ok(Some("result"));
            }
        }
        Ok(value.nominal())
    }

    pub(super) fn scalar_method(
        &mut self,
        value: &Data,
        key: &str,
    ) -> Check<Option<Rc<bindings::Definition>>> {
        if value.is_reference() {
            self.load_module(STRINGS, Module::Strings)?;
            return Ok(self.methods.get(STR_REF, key).cloned());
        }
        if matches!(
            value,
            Data::Scalar(Base::Float, _) | Data::Inferred(..) | Data::Pending(_)
        ) && Primitive::is_float_method(key)
        {
            self.load_module(FLOATS, Module::Floats)?;
            return Ok(self.methods.get("float", key).cloned());
        }
        if !matches!(
            value,
            Data::Scalar(Base::Str, _) | Data::Inferred(..) | Data::Pending(_)
        ) {
            return Ok(None);
        }
        self.load_module(STRINGS, Module::Strings)?;
        Ok(self.methods.get("str", key).cloned())
    }

    // The code and the declaration of the recursive type belong to one
    // module. An unqualified enum called value cannot supply this table.
    pub(super) fn json_primitive(&self, name: &str, site: &Node) -> Option<(usize, bool)> {
        let parse = match name {
            "json_parse" => true,
            "json_stringify" => false,
            _ => return None,
        };
        let root = self.bundled.loaded.get("std::data::json")?;
        if site.ancestors().last().as_ref() != Some(root) {
            return None;
        }
        Some((self.types.owner("std::data::json::value")?, parse))
    }

    pub(super) fn resolve_primitive(&self, name: &str, site: &Node) -> Option<Primitive> {
        if let Some(op) = Primitive::regular(name) {
            let root = self.bundled.loaded.get("std::text::regex")?;
            return (site.ancestors().last().as_ref() == Some(root)).then_some(op);
        }
        if let Some(op) = Primitive::column(name) {
            return self.link?.in_bundled_program(site).then_some(op);
        }
        if name == "str_line_block" {
            let file = self.bundled.loaded.get("std::io::file")?;
            return (site.ancestors().last().as_ref() == Some(file))
                .then_some(Primitive::LineBlock);
        }
        if name == "reference_rows" && self.link?.in_bundled_program(site) {
            return Some(Primitive::ReferenceRows);
        }
        if name == "reference_parts" && self.link?.in_bundled_program(site) {
            return Some(Primitive::ReferenceParts);
        }
        if name == "str_decimals" && self.link?.in_bundled_program(site) {
            return Some(Primitive::Decimals);
        }
        if name == "str_graphic_width" && self.link?.in_bundled_program(site) {
            return Some(Primitive::GraphicWidth);
        }
        Primitive::resolve(name)
    }

    pub(super) fn primitive_builtin(
        &mut self,
        env: &mut Env,
        op: Primitive,
        rest: &mut &[Node],
        site: &Node,
        names: Option<&[expression::NameArgument]>,
    ) -> Check<Data> {
        // §3.3. A strict primitive consumes positional arguments in order.
        // A single C tail can span several inputs, or just a prefix of them.
        let mut args = [0; 3];
        let mut group = None;
        for (index, &ty) in op.signature().0.iter().take(op.source_arity()).enumerate() {
            if group.is_none()
                && let Some((call, tail)) = rest.split_first()
                && call.kind() == K::CallTail
            {
                group = Some(call.children().peekable());
                *rest = tail;
            }
            let value = if let Some(names) = names {
                *rest = &rest[1..];
                names[index].evaluate(self, env)?
            } else if let Some(items) = &mut group {
                let item = items.next();
                if items.peek().is_none() {
                    group = None;
                }
                match item {
                    None => Data::unit(),
                    Some(arg) if apply::named_parts(&arg).is_some() => return Err(mismatch(&arg)),
                    Some(arg) => self.argument_value(env, arg)?,
                }
            } else {
                self.argument(env, rest, site)?
            };
            if op == Primitive::SliceRange && index == 1 {
                let Data::Range(range) = value else {
                    return Err(mismatch(site));
                };
                args = self.string_range(args[0], Rc::unwrap_or_clone(range), site)?;
                break;
            }
            if op == Primitive::Project && index == 1 {
                let Data::Columns(cols) = self.list_input(value) else {
                    return Err(mismatch(site));
                };
                let [widths, fields] = *cols else {
                    return Err(mismatch(site));
                };
                if !matches!(&cols.shape, lists::RowShape::List(x) if **x == lists::RowShape::Leaf)
                {
                    return Err(mismatch(site));
                }
                args[1] = self.pin_list(widths, Base::Int, site)?;
                args[2] = self.pin_list(fields, Base::Str, site)?;
                break;
            }
            let slot = &mut args[index];
            if op.list_input(index) {
                let Data::Sequence(i) = self.list_input(value) else {
                    return Err(mismatch(site));
                };
                *slot = self.pin_list(i, ty, site)?;
                continue;
            }
            let expr = self.scalar_input(value, site).require(ty, site)?;
            *slot = self.slot(expr);
        }
        if group.is_some() {
            return Err(error(site, Cause::Arity));
        }
        let value = self.primitive_call(op, args);
        if op == Primitive::Encode {
            self.load_library("std::text::bytes")?;
            let fields = Fields::from([("data".into(), value)]);
            return self.construct(BYTES.into(), Data::Record(None, Rc::new(fields)), site);
        }
        Ok(value)
    }

    // A handler reply or branch can supply either kind of end at runtime.
    // Resolve an open end against the source of this invocation.
    fn string_range(
        &mut self,
        source: usize,
        range: flow::Range,
        site: &Node,
    ) -> Check<[usize; 3]> {
        let start = self.slot(range.index_start());
        let stop = match (range.end, range.bounded) {
            (Some(last), None) => flow::increment(last),
            (end, bounded) => {
                let len = self.string_length(source).int(site)?;
                if let (Some(last), Some(flag)) = (end, bounded) {
                    Expr::Branch(
                        Box::new(flag),
                        Box::new(flow::increment(last)),
                        Box::new(len),
                    )
                } else {
                    len
                }
            }
        };
        Ok([source, start, self.slot(stop)])
    }

    // The explicit index_range function and assignments use checked
    // endpoints. Only a subscript read clips to the source length.
    pub(super) fn read_string_slice(
        &mut self,
        source: Data,
        range: &flow::Range,
        site: &Node,
    ) -> Check<Data> {
        let text = self.scalar_input(source, site).require(Base::Str, site)?;
        let slot = self.slot(text);
        let len = self.string_length(slot).int(site)?;
        let (start, end) = self.clipped_bounds(&len, range);
        Ok(self.primitive_call(Primitive::SliceRange, [slot, start, end]))
    }

    pub(super) fn slice_string(
        &mut self,
        source: Data,
        range: flow::Range,
        site: &Node,
    ) -> Check<Data> {
        let old = self.scalar_input(source, site).require(Base::Str, site)?;
        let slot = self.slot(old);
        let args = self.string_range(slot, range, site)?;
        Ok(self.primitive_call(Primitive::SliceRange, args))
    }

    pub(super) fn splice_string(
        &mut self,
        source: Data,
        range: flow::Range,
        insert: Expr,
        site: &Node,
    ) -> Check<Data> {
        let old = self.scalar_input(source, site).require(Base::Str, site)?;
        let slot = self.slot(old);
        let args = self.string_range(slot, range, site)?;
        let Data::Tuple(parts) = self.primitive_call(Primitive::SplitRange, args) else {
            unreachable!()
        };
        let left = parts[0].clone().require(Base::Str, site)?;
        let right = parts[1].clone().require(Base::Str, site)?;
        let prefix = Expr::Binary(Op::Append, Box::new(left), Box::new(insert));
        Ok(self.store(
            Base::Str,
            Expr::Binary(Op::Append, Box::new(prefix), Box::new(right)),
        ))
    }

    // Host io_err payloads were strings in Y2. The private path still
    // supplies exactly those bytes to the same lossy UTF-8 conversion.
    pub(super) fn path_text(&mut self, fields: &Fields, site: &Node) -> Check<Data> {
        let Some(Data::Record(Some(owner), bytes)) = fields.get("raw") else {
            return Err(mismatch(site));
        };
        let Some(Data::Sequence(i)) = bytes.get("data") else {
            return Err(mismatch(site));
        };
        if owner != BYTES {
            return Err(mismatch(site));
        }
        let input = self.pin_list(*i, Base::Int, site)?;
        Ok(self.primitive_call(Primitive::DecodeLossy, [input, 0, 0]))
    }

    pub(super) fn string_length(&mut self, source: usize) -> Data {
        self.primitive_call(Primitive::Length, [source, 0, 0])
    }

    fn primitive_call(&mut self, op: Primitive, args: [usize; 3]) -> Data {
        let result = self.cells.len();
        self.steps
            .push(Step::Primitive(Box::new(Call { op, args, result })));
        if op == Primitive::Rows {
            let widths = self.fixed_list_slot(Expr::Literal(Value::Num(0.into())), Base::Int);
            let fields = self.fixed_list_slot(product::text(""), Base::Str);
            return Data::Columns(lists::Columns {
                shape: lists::RowShape::List(Rc::new(lists::RowShape::Leaf)),
                slots: Rc::from([widths, fields]),
            });
        }
        let mut allocate = |&ty: &Base| {
            if op.list_result() {
                let seed = match ty {
                    Base::Str => product::text(""),
                    Base::Int => Expr::Literal(Value::Num(0.into())),
                    Base::Float => Expr::Literal(Value::Float(0)),
                    Base::Bool => Expr::Literal(Value::Bit(false)),
                    _ => unreachable!(),
                };
                let i = self.fixed_list_slot(seed, ty);
                return Data::Sequence(i);
            }
            let slot = self.transfer_cell(match ty {
                Base::Str => product::text(""),
                Base::Bool => Expr::Literal(Value::Bit(false)),
                Base::Int => Expr::Literal(Value::Num(0.into())),
                Base::Float => Expr::Literal(Value::Float(0)),
                _ => unreachable!(),
            });
            Data::Scalar(ty, Expr::Read(slot + 1))
        };
        match op.signature().1 {
            [one] => allocate(one),
            fields => Data::Tuple(fields.iter().map(allocate).collect()),
        }
    }
}
