//! §2.4. Keys refer to declarations, including for named imports and
//! overlapping globs. Only lookup reports ambiguity between distinct keys.
use super::super::{binders, prelude::Module, script::exports};
use super::*;
use std::collections::hash_map::Entry;

#[derive(Default)]
pub(in super::super) struct Imports {
    explicit: HashMap<String, String>,
    opened: HashMap<String, Option<String>>,
}

impl Imports {
    pub(super) fn open(
        &mut self,
        lib: &Prelude,
        name: String,
        key: String,
    ) -> Result<(), Diagnostic> {
        let implicit = lib.exports.opens_constructor(&name)
            || implicit_values(lib)?
                .get(&name)
                .is_some_and(|other| other != &key);
        match self.opened.entry(name) {
            Entry::Vacant(entry) => {
                entry.insert((!implicit).then_some(key));
            }
            Entry::Occupied(mut entry) => {
                if implicit || entry.get().as_ref() != Some(&key) {
                    *entry.get_mut() = None;
                }
            }
        }
        Ok(())
    }

    pub(super) fn bind(
        &mut self,
        site: &Node,
        alias: String,
        key: String,
    ) -> Result<(), Diagnostic> {
        match self.explicit.entry(alias) {
            Entry::Vacant(entry) => {
                entry.insert(key);
            }
            Entry::Occupied(entry) if *entry.get() != key => {
                let (name, _) = effects::spelling(entry.key());
                return Err(error(site, Cause::Duplicate(name.into())));
            }
            Entry::Occupied(_) => (),
        }
        Ok(())
    }

    pub(in super::super) fn lookup(
        &self,
        name: &str,
        site: &Node,
    ) -> Result<Option<&str>, Diagnostic> {
        if let Some(key) = self.explicit.get(name) {
            return Ok(Some(key));
        }
        match self.opened.get(name) {
            Some(None) => Err(error(site, Cause::Ambiguous(name.into()))),
            other => Ok(other.and_then(|k| k.as_deref())),
        }
    }

    // Inspect the installed keys, after reexports and renames. A glob
    // conflict must still report Ambiguous at the original use site.
    // A possible structure key is enough to keep the local spelling.
    pub(super) fn include_constructors(
        &self,
        structures: &NameMap<StructureDeclaration>,
        names: &mut NameFilter,
    ) {
        let explicit = self.explicit.iter().map(|(n, k)| (n, Some(k)));
        let opened = self.opened.iter().map(|(n, k)| (n, k.as_ref()));
        for (name, key) in explicit.chain(opened) {
            if key.is_none_or(|k| {
                k == super::super::prelude::REFERENCE_KEY || structures.may_contain(k)
            }) {
                names.include(name);
            }
        }
    }

    pub(in super::super) fn spellings(&self) -> impl Iterator<Item = &str> {
        self.explicit
            .keys()
            .chain(self.opened.keys())
            .map(String::as_str)
    }

    pub(in super::super) fn has_named(&self) -> bool {
        !self.explicit.is_empty()
    }

    pub(in super::super) fn named(&self, name: &str) -> Option<&str> {
        self.explicit.get(name).map(String::as_str)
    }

    pub(in super::super) fn conflicts(&self, name: &str) -> bool {
        self.explicit.contains_key(name)
    }

    // Derive the names from the bundled Yulang module, including private
    // helpers only in its defining environment. Do not load the executable
    // bodies until the driver has installed the modules they depend on.
    pub(in super::super) fn library(
        &mut self,
        lib: &Prelude,
        node: &Node,
    ) -> Result<Option<&'static str>, Diagnostic> {
        let request = Request::parse(node)?;
        let Some((path, module)) = request.library() else {
            return Ok(None);
        };
        if reexports::visibility(node).is_some() {
            return Err(unsupported(node));
        }
        let keys = library_keys(lib, path, module)?;
        let Request {
            glob, single, end, ..
        } = request;
        named_imports(node, single, end, |name, alias| {
            let key = keys
                .get(&name)
                .cloned()
                .ok_or_else(|| error(node, Cause::Unknown(name.clone())))?;
            self.bind_as(node, name, alias, key)
        })?;
        if let Some(glob) = glob {
            self.open_glob(lib, keys, &glob)?;
        }
        Ok(Some(path))
    }

    pub(in super::super) fn companion(
        &mut self,
        lib: &Prelude,
        node: &Node,
        owners: &super::super::script::result_members::Keys,
        bands: &super::super::access::Bands,
    ) -> Result<bool, Diagnostic> {
        let Request {
            names,
            glob,
            single,
            end,
            ..
        } = Request::parse(node)?;
        let [owner] = names.as_slice() else {
            return Ok(false);
        };
        let Some(keys) = owners.get(owner) else {
            return Ok(false);
        };
        let keys: HashMap<_, _> = keys
            .iter()
            .filter(|(_, (_, access))| access.reaches(node, bands))
            .map(|(name, (key, _))| (name.clone(), key.clone()))
            .collect();
        named_imports(node, single, end, |name, alias| {
            let key = keys
                .get(&name)
                .cloned()
                .ok_or_else(|| error(node, Cause::Unknown(name.clone())))?;
            self.bind_as(node, name, alias, key)
        })?;
        if let Some(glob) = glob {
            self.open_glob(lib, keys, &glob)?;
        }
        Ok(true)
    }

    pub(super) fn open_glob(
        &mut self,
        lib: &Prelude,
        mut keys: HashMap<String, String>,
        group: &Node,
    ) -> Result<(), Diagnostic> {
        for name in exclusions(group)? {
            keys.remove(&name);
        }
        for (name, key) in keys {
            self.open(lib, name, key)?;
        }
        Ok(())
    }

    pub(super) fn bind_as(
        &mut self,
        site: &Node,
        name: String,
        alias: Option<Node>,
        key: String,
    ) -> Result<(), Diagnostic> {
        let alias = alias_name(name, alias)?;
        self.bind(site, alias, key)
    }
}

fn operator_name(n: &Node) -> Result<String, Diagnostic> {
    let op = one(n, K::OperatorName)?;
    tokens(&op)
        .find(|t| t.kind() == K::Operator)
        .map(|t| t.text().to_owned())
        .ok_or_else(|| unsupported(n))
}

fn import_name(n: &Node) -> Result<String, Diagnostic> {
    if n.first_child().is_some() && tokens(n).next().is_none() {
        operator_name(n)
    } else if n.first_child().is_none() && tokens(n).count() == 1 {
        identifier(n)
    } else {
        Err(unsupported(n))
    }
}

pub(super) struct Request {
    pub route: Option<bands::Route>,
    pub names: Vec<String>,
    pub glob: Option<Node>,
    pub single: Option<String>,
    pub end: Option<Node>,
}

impl Request {
    pub fn parse(node: &Node) -> Result<Self, Diagnostic> {
        let tree = one(node, K::UseTree)?;
        let mut parts = tree.children();
        let path = parts
            .next()
            .filter(|n| n.kind() == K::UsePath)
            .ok_or_else(|| unsupported(node))?;
        let mut names: Vec<_> = tokens(&path)
            .filter(|t| t.kind() == K::Identifier)
            .map(|t| t.text().to_owned())
            .collect();
        if path.first_child().is_some() {
            names.push(operator_name(&path)?);
        }
        let mut parts = parts.peekable();
        let end = parts.next_if(|n| n.kind() != K::UseQualifiers);
        let version = parts
            .next()
            .map(|qualifiers| {
                let version = one(&qualifiers, K::UseVersion)?;
                let token = tokens(&version)
                    .next()
                    .ok_or_else(|| unsupported(&version))?;
                Ok::<_, Diagnostic>(token.text().to_owned())
            })
            .transpose()?;
        if parts.next().is_some() {
            return Err(unsupported(node));
        }
        let route = bands::Route::parse(&tree, &path, &mut names, version)?;
        // Inspect only immediate group entries. A nested path has its
        // own terminal and must never make the enclosing module a glob.
        let glob = end.as_ref().and_then(|n| match n.kind() {
            K::UseGlob => Some(n.clone()),
            K::UseGroup => n.children().find_map(group_star),
            _ => None,
        });
        let single = if glob.is_some() || end.as_ref().is_some_and(|n| n.kind() == K::UseGroup) {
            None
        } else {
            Some(names.pop().ok_or_else(|| unsupported(node))?)
        };
        Ok(Self {
            route,
            names,
            glob,
            single,
            end,
        })
    }

    // The executable-module loader must not initialize the prelude again.
    // This catalogue entry handles named references; leave glob loading to
    // the existing path until the full bundled export surface is available.
    pub fn reference_names(&self, site: &Node) -> Option<String> {
        if self.route.is_some() || self.glob.is_some() {
            return None;
        }
        let path = self.names.join("::");
        if !Prelude::reference_module(&path) {
            return None;
        }
        let mut only_references = true;
        named_imports(site, self.single.clone(), self.end.clone(), |name, _| {
            only_references &= name == "ref";
            Ok(())
        })
        .ok()?;
        only_references.then_some(path)
    }

    // These prelude modules contain only public role declarations.
    // A plain glob is already handled by Prelude::already_open.
    pub fn role_module(&self) -> Option<Module> {
        if self.route.is_some() || self.end.as_ref().is_some_and(|n| n.kind() == K::UseGlob) {
            return None;
        }
        match self.names.as_slice() {
            [std, name] if std == "std" && name == "num" => Some(Module::Num),
            [std, group, name] if std == "std" => match (group.as_str(), name.as_str()) {
                ("core", "fmt") => Some(Module::Format),
                ("core", "cmp") => Some(Module::Cmp),
                ("data", "fold") => Some(Module::Fold),
                _ => None,
            },
            _ => None,
        }
    }

    pub fn library(&self) -> Option<(&'static str, Module)> {
        if self.route.is_some() {
            return None;
        }
        Module::values(&self.names.join("::"))
    }
}

// Imported values have the same identity through an implicit and an
// explicit glob. Compute that identity once per prelude, on first use.
pub(in super::super) fn implicit_values(
    lib: &Prelude,
) -> Result<&HashMap<String, String>, Diagnostic> {
    let cache = lib.implicit_values();
    if let Some(values) = cache.get() {
        return Ok(values);
    }
    let mut values = library_keys(lib, "std::io::console", Module::Console)?;
    for (path, module, enabled) in [
        (
            "std::control::junction",
            Module::Junction,
            lib.standard_junction,
        ),
        ("std::control::nondet", Module::Nondet, lib.standard_nondet),
    ] {
        if enabled {
            values.extend(library_keys(lib, path, module)?);
        }
    }
    Ok(cache.get_or_init(|| values))
}

pub(in super::super) fn library_keys(
    lib: &Prelude,
    path: &str,
    module: Module,
) -> Result<HashMap<String, String>, Diagnostic> {
    library_declarations(lib, path, module, |_, _| {})
}

// A linked constructor and its annotation must share the qualified
// identity of the exported structure, even through a renamed use.
pub(super) fn library_declarations(
    lib: &Prelude,
    path: &str,
    module: Module,
    mut structure: impl FnMut(&Node, &str),
) -> Result<HashMap<String, String>, Diagnostic> {
    let mut keys = HashMap::new();
    let source = lib.bundled(module)?;
    for (name, _) in operation_exports(&source)? {
        keys.insert(name.clone(), format!("{path}::{name}"));
    }
    for item in source
        .children()
        .filter(|item| matches!(item.kind(), K::EnumDeclaration | K::StructDeclaration))
    {
        if tokens(&item).any(|t| t.kind() == K::PubKw) {
            let name = identifier(&item)?;
            let key = format!("{path}::{name}");
            if item.kind() == K::StructDeclaration {
                structure(&item, &key);
            }
            keys.insert(name, key);
        }
    }
    for item in source.children().filter(exports::public) {
        let pat = item
            .first_child()
            .and_then(|h| h.first_child())
            .ok_or_else(|| unsupported(&item))?;
        for name in binders::names(&pat)? {
            let key = format!("{path}::{name}");
            keys.insert(name, key);
        }
    }
    Ok(keys)
}

pub(super) fn exclusions(group: &Node) -> Result<HashSet<String>, Diagnostic> {
    group
        .children()
        .map(|excluded| {
            if excluded.kind() != K::UseExclusion {
                return Err(unsupported(&excluded));
            }
            import_name(&excluded)
        })
        .collect()
}

pub(super) fn alias_name(name: String, alias: Option<Node>) -> Result<String, Diagnostic> {
    match alias {
        None => Ok(name),
        Some(a) if a.kind() == K::UseAlias => identifier(&a),
        Some(a) => Err(unsupported(&a)),
    }
}

fn group_star(tree: Node) -> Option<Node> {
    tree.first_child().filter(|n| n.kind() == K::UseGlob)
}

// Look up and bind each name in source order, including within a group.
// An earlier duplicate must still be diagnosed before a later missing name.
pub(super) fn named_imports(
    node: &Node,
    single: Option<String>,
    end: Option<Node>,
    mut bind: impl FnMut(String, Option<Node>) -> Result<(), Diagnostic>,
) -> Result<(), Diagnostic> {
    if let Some(name) = single {
        bind(name, end)?;
    } else if let Some(group) = end {
        if group.kind() == K::UseGlob {
            return Ok(());
        }
        for item in group.children() {
            if group_star(item.clone()).is_some() {
                continue;
            }
            let mut parts = item.children();
            let name = parts
                .next()
                .filter(|n| n.kind() == K::UsePath)
                .ok_or_else(|| unsupported(&item))?;
            bind(import_name(&name)?, parts.next())?;
            if parts.next().is_some() {
                return Err(unsupported(&item));
            }
        }
    } else {
        return Err(unsupported(node));
    }
    Ok(())
}

// Keep the operation's original parent. Only public signatures of the
// re-exported act introduce operations, never its private helper bodies.
pub(in super::super) fn operation_exports(
    source: &Node,
) -> Result<Vec<(String, Node)>, Diagnostic> {
    use super::super::{acts, children, declarations};
    let mut ops = Vec::new();
    for item in source
        .children()
        .filter(|n| n.kind() == K::UseDeclaration && tokens(n).any(|t| t.kind() == K::PubKw))
    {
        let name = declarations::glob(&item)?;
        for act in source.children().filter(|n| n.kind() == K::ActDeclaration) {
            let [head, block] = children(&act, [K::TypeExpression, K::IndentedStatementBlock])?;
            if identifier(&head)? != name {
                continue;
            }
            for stmt in acts::statements(&block) {
                let binding = one(&stmt, K::BindingStatement)?;
                if exports::public(&binding)
                    && let (pat, None) = acts::member_parts(&binding, &[K::PubKw, K::OurKw])?
                {
                    let id = pat.first_child().ok_or_else(|| unsupported(&pat))?;
                    ops.push((identifier(&id)?, head.clone()));
                }
            }
        }
    }
    Ok(ops)
}

// Collect spellings, not declaration keys. A local definition or a named
// import can disambiguate two globs, also in an enclosing chapter scope.
impl<'a> At<'a> {
    pub fn visible_values(self, site: &Node) -> impl Iterator<Item = &'a str> {
        let mut names = HashSet::new();
        let mut scope = Some(self.link.owners[self.position]);
        while let Some(id) = scope {
            let frame = &self.link.scopes[id];
            names.extend(frame.local.keys());
            names.extend(frame.imports.explicit.keys());
            names.extend(frame.imports.opened.keys());
            scope = frame.parent;
        }
        names
            .into_iter()
            .map(String::as_str)
            .filter(|name| !effects::spelling(name).1)
            .filter(move |name| matches!(self.lookup(name, site), Ok(Some(_))))
    }
}
