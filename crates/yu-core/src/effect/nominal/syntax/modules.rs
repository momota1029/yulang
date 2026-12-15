//! §2.2–4. Collect module boundaries before resolving any value.
//! Each value is identified by a declaration position in the linked
//! stream. Qualification cannot accidentally expose a later private
//! shadow of an exported value. See Fresh.ModuleScope.
use super::{Cause, Diagnostic, K, Node, Prelude, error, identifier, one, tokens, unsupported};
use std::{
    collections::{HashMap, HashSet},
    fs,
    path::{Path, PathBuf},
};

mod imports;
pub(super) use imports::{Imports, operation_exports};

#[derive(Default)]
pub(super) struct Link {
    pub libraries: std::collections::BTreeSet<&'static str>,
    items: Vec<Node>,
    // Single-file scripts can destructure multiple values at one position.
    pub flat: bool,
    // Type-only headers have no initialization position. Constructors
    // share the lexical stream with values, even though their declarations
    // do not execute initializers.
    structures: HashMap<String, (String, usize)>,
    annotations: HashMap<Node, String>,
    pub headers: Vec<Node>,
    sources: Vec<(Node, std::sync::Arc<Path>)>,
    owners: Vec<usize>,
    scopes: Vec<Scope>,
    // Test modules are deliberately not installed as public namespaces.
    test_modules: Vec<(usize, String)>,
    test_reads: Option<Box<TestReads>>,
}

struct TestReads {
    positions: HashMap<String, usize>,
    edges: std::cell::RefCell<Vec<Vec<usize>>>,
}

#[derive(Debug, PartialEq, Eq)]
pub enum ModuleError {
    NoDirectory(String),
    Missing(PathBuf, PathBuf),
    Conflict(PathBuf, PathBuf),
    Cycle(PathBuf),
    Io(PathBuf, std::io::ErrorKind),
}

#[derive(Default)]
struct Scope {
    parent: Option<usize>,
    segment: Option<(String, bool)>,
    children: HashMap<String, (usize, bool)>,
    local: HashMap<String, Vec<usize>>,
    exported: HashMap<String, usize>,
    imports: Imports,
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
    node.kind() == K::ModDeclaration || file_import(&node).is_some()
}

impl Link {
    // §2.1. Imports are already resolved by the script loader. Reuse
    // module lookup for local forward references and lexical shadowing.
    pub fn file_scope(items: &[Node]) -> Result<Self, Diagnostic> {
        let mut frame = Scope::default();
        for (position, item) in items.iter().enumerate() {
            if item.kind() != K::BindingStatement {
                continue;
            }
            let head = item.first_child().ok_or_else(|| unsupported(item))?;
            let pattern = one(&head, K::Pattern)?;
            for mut name in super::binders::names(&pattern)? {
                if name.starts_with('&') {
                    name.replace_range(..1, "$");
                }
                frame.local.entry(name).or_default().push(position);
            }
        }
        Ok(Self {
            items: items.to_vec(),
            flat: true,
            owners: vec![0; items.len()],
            scopes: vec![frame],
            ..Self::default()
        })
    }

    pub fn collect(
        lib: &Prelude,
        root: &Node,
        path: Option<&Path>,
        test: bool,
    ) -> Result<Self, Diagnostic> {
        let mut link = Link::default();
        let mut pending = Vec::new();
        let mut active = HashSet::new();
        let folder = path.and_then(Path::parent);
        if let Some(file) = path.and_then(|p| p.canonicalize().ok()) {
            active.insert(file);
        }
        let mut loader = Loader {
            lib,
            test,
            link: &mut link,
            pending: &mut pending,
            active,
        };
        loader.collect(None, root, folder)?;
        // Module segments are installed by mount after each child is
        // collected. Qualify constructors only once the path is complete.
        for (i, item) in link.items.iter().enumerate() {
            if matches!(item.kind(), K::StructDeclaration | K::TypeDeclaration) {
                let at = link.at(i);
                let name = at.qualified_name(&identifier(item)?, false).unwrap();
                link.structures.insert(at.key(), (name, i));
            }
        }
        for (owner, node) in pending {
            link.import(lib, owner, &node)
                .map_err(|e| link.locate(&node, e))?;
        }
        for frame in &link.scopes {
            if frame.imports.has_named()
                && let Some((id, name)) = frame
                    .local
                    .iter()
                    .filter(|(name, _)| frame.imports.conflicts(name))
                    .map(|(name, ids)| (ids[0], name))
                    .min_by_key(|p| p.0)
            {
                let site = &link.items[id];
                return Err(link.locate(site, error(site, Cause::Duplicate(name.clone()))));
            }
        }
        // Open row inference may defer a type it cannot represent. Resolve
        // names first so a private or ambiguous annotation cannot disappear
        // on that path, even in an unused declaration.
        if !link.structures.is_empty() {
            for (i, item) in link.items.iter().enumerate() {
                for ty in item
                    .descendants()
                    .filter(|node| node.kind() == K::TypeExpression)
                {
                    if let Some(owner) = link
                        .resolve_annotation(i, &ty)
                        .map_err(|e| link.locate(&ty, e))?
                    {
                        link.annotations.insert(ty, owner.to_owned());
                    }
                }
            }
        }
        Ok(link)
    }

    pub fn structure(&self, key: &str) -> Option<&str> {
        self.structures.get(key).map(|(name, _)| name.as_str())
    }

    pub fn structure_position(&self, name: &str) -> Option<usize> {
        self.structures
            .values()
            .find_map(|(owner, i)| (owner == name).then_some(*i))
    }

    pub fn local_structure(
        &self,
        position: Option<usize>,
        name: &str,
        site: &Node,
    ) -> Result<Option<&str>, Diagnostic> {
        if self.structures.is_empty() {
            return Ok(None);
        }
        let Some(i) = position else { return Ok(None) };
        let Some(key) = self.at(i).lookup(name, site)? else {
            return Ok(None);
        };
        Ok(self.structure(&key))
    }

    // Type annotations may be revisited at a call site in a different
    // module. Use the declaration containing the original annotation.
    pub fn structure_annotation(&self, ty: &Node) -> Option<&str> {
        self.annotations.get(ty).map(String::as_str)
    }

    fn resolve_annotation(&self, i: usize, ty: &Node) -> Result<Option<&str>, Diagnostic> {
        let mut parts = ty.children().peekable();
        parts.next_if(|n| n.kind() == K::BracketRow);
        let path: Vec<_> =
            std::iter::from_fn(|| parts.next_if(|n| n.kind() == K::TypePathTail)).collect();
        let Ok(name) = identifier(ty) else {
            return Ok(None);
        };
        let owner = if path.is_empty() {
            self.local_structure(Some(i), &name, ty)?
        } else {
            let at = self.at(i);
            if !at.has_module(&name) {
                return Ok(None);
            }
            self.structure(&at.path(ty, &path)?)
        };
        // A compound annotation still needs its own type rule.
        Ok(if parts.next().is_none() { owner } else { None })
    }

    // Record the same resolved keys as the compiler. In particular a
    // qualified access or an alias may refer to a shadowed declaration.
    pub fn trace_tests(&mut self) {
        self.test_reads = Some(Box::new(TestReads {
            positions: (0..self.items.len())
                .map(|i| (self.at(i).key(), i))
                .collect(),
            edges: std::cell::RefCell::new(vec![Vec::new(); self.items.len()]),
        }));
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
            for (name, ids) in &frame.local {
                for &id in ids {
                    if self.items[id].kind() == K::BindingStatement {
                        cases.push((id, format!("{path}::{name}"), self.items[id].clone()));
                    }
                }
            }
            cases[start..].sort_unstable_by_key(|case| case.0);
        }
        cases
    }

    pub fn stream<'a>(link: Option<&'a Link>, root: &'a Node) -> impl Iterator<Item = Node> + 'a {
        root.children()
            .filter(move |_| link.is_none())
            .chain(link.into_iter().flat_map(|l| l.items.iter().cloned()))
    }

    pub fn locate(&self, site: &Node, mut d: Diagnostic) -> Diagnostic {
        if d.source.is_none() && !self.sources.is_empty() {
            let root = site.ancestors().last().expect("syntax root");
            d.source = self
                .sources
                .iter()
                .find(|(n, _)| *n == root)
                .map(|(_, f)| f.clone());
        }
        d
    }

    // A companion body can fall between two initializer positions.
    // Its lexical predecessor is not the binding being initialized.
    pub fn value_key(
        &self,
        position: Option<usize>,
        name: &str,
        site: &Node,
        prebound: bool,
    ) -> Result<Option<String>, Diagnostic> {
        if !self.flat {
            return position.map_or(Ok(None), |i| self.at(i).lookup(name, site));
        }
        if position.is_none()
            && self.items.first().and_then(Node::parent) != site.ancestors().last()
        {
            return Ok(None);
        }
        let Some(ids) = self.scopes[0].local.get(name) else {
            return Ok(None);
        };
        let k = match position {
            Some(i) => ids.partition_point(|&id| id <= i),
            None => ids.partition_point(|&id| {
                self.items[id].text_range().start() <= site.text_range().start()
            }),
        };
        Ok(self.local_key(ids, k, position, name, prebound))
    }

    fn local_key(
        &self,
        ids: &[usize],
        k: usize,
        current: Option<usize>,
        name: &str,
        prebound: bool,
    ) -> Option<String> {
        // A definition shadows an existing binding from its declaration.
        // With no predecessor the first declaration is visible forward.
        if k == 0 && prebound {
            return None;
        }
        let mut id = ids[k.saturating_sub(1)];
        if Some(id) == current
            && self.items[id].kind() == K::BindingStatement
            && !function(&self.items[id])
        {
            // A value does not bind its own RHS.
            id = ids[k.checked_sub(2)?];
        }
        Some(self.at(id).binding_key(name))
    }

    pub fn at(&self, position: usize) -> At<'_> {
        At {
            link: self,
            position,
        }
    }

    fn namespace(
        &self,
        mut owner: usize,
        path: &[String],
        site: &Node,
    ) -> Result<usize, Diagnostic> {
        let Some((head, rest)) = path.split_first() else {
            return Err(unsupported(site));
        };
        let mut current = loop {
            let frame = &self.scopes[owner];
            if let Some(&(i, _)) = frame.children.get(head) {
                break i;
            }
            owner = frame
                .parent
                .ok_or_else(|| error(site, Cause::Unknown(head.clone())))?;
        };
        for name in rest {
            let Some(&(next, true)) = self.scopes[current].children.get(name) else {
                return Err(error(site, Cause::Unknown(name.clone())));
            };
            current = next;
        }
        Ok(current)
    }

    fn import(&mut self, lib: &Prelude, owner: usize, node: &Node) -> Result<(), Diagnostic> {
        if tokens(node).any(|t| matches!(t.kind(), K::PubKw | K::OurKw)) {
            return Err(unsupported(node));
        }
        let local_file = file_import(node).is_some();
        if !local_file && let Some(path) = self.scopes[owner].imports.library(lib, node)? {
            self.libraries.insert(path);
            return Ok(());
        }
        let tree = one(node, K::UseTree)?;
        let mut parts = tree.children();
        let path = parts
            .next()
            .filter(|x| x.kind() == K::UsePath)
            .ok_or_else(|| unsupported(node))?;
        let mut names: Vec<_> = tokens(&path)
            .filter(|t| t.kind() == K::Identifier)
            .map(|t| t.text().to_owned())
            .collect();
        let end = parts.next();
        if parts.next().is_some() {
            return Err(unsupported(node));
        }
        let glob = end.as_ref().is_some_and(|n| n.kind() == K::UseGlob);
        if !local_file
            && glob
            && end.as_ref().is_some_and(|n| n.first_child().is_none())
            && (lib.already_open(&names.join("::"))
                || names == ["std", "control", "flow"]
                || names == ["std", "control", "junction"]
                || names == ["std", "data", "fold"])
        {
            return Ok(());
        }
        let single = if glob || end.as_ref().is_some_and(|n| n.kind() == K::UseGroup) {
            None
        } else {
            Some(names.pop().ok_or_else(|| unsupported(node))?)
        };
        let from = self.namespace(owner, &names, node)?;
        // Only a glob needs the whole export table. A named use reads
        // the original declaration position directly, even for self imports.
        if glob {
            let keys = self.scopes[from]
                .exported
                .iter()
                .map(|(name, &id)| (name.clone(), self.at(id).key()))
                .collect();
            return self.scopes[owner]
                .imports
                .open_glob(lib, keys, end.as_ref().unwrap());
        }
        imports::named_imports(node, single, end, |name, alias| {
            let &id = self.scopes[from]
                .exported
                .get(&name)
                .ok_or_else(|| error(node, Cause::Unknown(name.clone())))?;
            let key = self.at(id).key();
            self.scopes[owner].imports.bind_as(node, name, alias, key)
        })
    }
}

impl At<'_> {
    pub fn has_module(self, name: &str) -> bool {
        let mut scope = Some(self.link.owners[self.position]);
        while let Some(i) = scope {
            let frame = &self.link.scopes[i];
            if frame.children.contains_key(name) {
                return true;
            }
            scope = frame.parent;
        }
        false
    }

    // Internal keys never become part of a user-facing identifier.
    pub fn key(self) -> String {
        format!("@{}", self.position)
    }

    // Match namespace(): the entry scope can name direct children;
    // every subsequent segment must itself be exported.
    pub fn public_name(self, name: &str) -> Option<String> {
        self.qualified_name(name, true)
    }

    fn qualified_name(self, name: &str, public: bool) -> Option<String> {
        let mut path = vec![name];
        let mut current = self.link.owners[self.position];
        while let Some(parent) = self.link.scopes[current].parent {
            if let Some((segment, exported)) = &self.link.scopes[current].segment {
                if public && parent != 0 && !exported {
                    return None;
                }
                path.push(segment);
            } else if public {
                return None;
            } else if let Some((_, name)) =
                self.link.test_modules.iter().find(|(i, _)| *i == current)
            {
                path.push(name);
            }
            current = parent;
        }
        path.reverse();
        Some(path.join("::"))
    }

    pub fn binding_key(self, name: &str) -> String {
        if self.link.flat {
            format!("@{}:{name}", self.position)
        } else {
            self.key()
        }
    }

    fn resolved(self, key: String) -> String {
        if let Some(reads) = &self.link.test_reads
            && let Some(&id) = reads.positions.get(&key)
        {
            reads.edges.borrow_mut()[self.position].push(id);
        }
        key
    }

    pub fn lookup(self, name: &str, site: &Node) -> Result<Option<String>, Diagnostic> {
        let mut scope = Some(self.link.owners[self.position]);
        while let Some(i) = scope {
            let frame = &self.link.scopes[i];
            if let Some(ids) = frame.local.get(name) {
                let k = ids.partition_point(|&id| id <= self.position);
                if let Some(key) = self
                    .link
                    .local_key(ids, k, Some(self.position), name, false)
                {
                    return Ok(Some(self.resolved(key)));
                }
            }
            if let Some(key) = frame.imports.lookup(name, site)? {
                return Ok(Some(self.resolved(key.to_owned())));
            }
            scope = frame.parent;
        }
        Ok(None)
    }

    pub fn path(self, head: &Node, tails: &[Node]) -> Result<String, Diagnostic> {
        let (last, rest) = tails.split_last().ok_or_else(|| unsupported(head))?;
        let mut path = vec![identifier(head)?];
        for n in rest {
            path.push(identifier(n)?);
        }
        let i = self
            .link
            .namespace(self.link.owners[self.position], &path, head)?;
        let name = identifier(last)?;
        let id = self.link.scopes[i]
            .exported
            .get(&name)
            .ok_or_else(|| error(last, Cause::Unknown(name)))?;
        Ok(self.resolved(self.link.at(*id).key()))
    }
}

pub(super) fn function(item: &Node) -> bool {
    item.first_child()
        .and_then(|h| h.first_child())
        .is_some_and(|p| {
            p.children()
                .any(|c| matches!(c.kind(), K::PatternCallTail | K::PatternMlApplicationTail))
        })
}

struct Loader<'a> {
    lib: &'a Prelude,
    test: bool,
    link: &'a mut Link,
    pending: &'a mut Vec<(usize, Node)>,
    active: HashSet<PathBuf>,
}

impl Loader<'_> {
    fn collect(
        &mut self,
        parent: Option<usize>,
        root: &Node,
        folder: Option<&Path>,
    ) -> Result<usize, Diagnostic> {
        let id = self.link.scopes.len();
        self.link.scopes.push(Scope {
            parent,
            ..Default::default()
        });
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
                        let next = folder.map(|base| base.join(name.as_deref().unwrap_or("")));
                        self.collect(Some(id), &block, next.as_deref())?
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
                // Inline acts retain their lexical module in the syntax tree.
                // File modules need an explicit cross-file scope link.
                K::ActDeclaration
                    if parent.is_none() || root.kind() == K::IndentedStatementBlock => {}
                K::RoleDeclaration | K::ImplDeclaration if parent.is_none() => {
                    self.link.headers.push(node);
                    continue;
                }
                K::UseDeclaration => {
                    if let Some(tree) = file_import(&node) {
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
                    self.pending.push((id, node));
                    continue;
                }
                K::BindingStatement | K::StructDeclaration | K::TypeDeclaration => {
                    if super::aliases::declaration(&node) {
                        return Err(unsupported(&node));
                    }
                    let (head, binder) = if node.kind() != K::BindingStatement {
                        (node.clone(), node.clone())
                    } else {
                        let head = node.first_child().ok_or_else(|| unsupported(&node))?;
                        let pat = one(&head, K::Pattern)?;
                        let binder = pat
                            .first_child()
                            .filter(|n| n.kind() == K::IdentifierPattern)
                            .ok_or_else(|| unsupported(&pat))?;
                        (head, binder)
                    };
                    let name = identifier(&binder)?;
                    let index = self.link.items.len();
                    let scope = &mut self.link.scopes[id];
                    scope.local.entry(name.clone()).or_default().push(index);
                    if tokens(&head).any(|t| matches!(t.kind(), K::PubKw | K::OurKw))
                        && scope.exported.insert(name.clone(), index).is_some()
                    {
                        return Err(error(&binder, Cause::Duplicate(name)));
                    }
                }
                K::OperatorChain | K::PostfixIfExpression => {}
                _ => return Err(unsupported(&node)),
            }
            self.link.owners.push(id);
            self.link.items.push(node);
        }
        Ok(id)
    }

    fn mount(
        &mut self,
        id: usize,
        name: String,
        child: usize,
        node: &Node,
    ) -> Result<(), Diagnostic> {
        let exported = tokens(node).any(|t| matches!(t.kind(), K::PubKw | K::OurKw));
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
        folder: Option<&Path>,
        name: &str,
        node: &Node,
    ) -> Result<usize, Diagnostic> {
        let failure = |e| error(node, Cause::ModuleLoad(Box::new(e)));
        let dir = folder.ok_or_else(|| failure(ModuleError::NoDirectory(name.into())))?;
        let base = dir.join(name);
        let flat = base.with_extension("yu");
        let nested = base.join("mod.yu");
        let file = match (flat.is_file(), nested.is_file()) {
            (true, false) => flat,
            (false, true) => nested,
            (true, true) => return Err(failure(ModuleError::Conflict(flat, nested))),
            (false, false) => return Err(failure(ModuleError::Missing(flat, nested))),
        };
        let io = |e: std::io::Error| failure(ModuleError::Io(file.clone(), e.kind()));
        let path = file.canonicalize().map_err(io)?;
        if !self.active.insert(path.clone()) {
            return Err(failure(ModuleError::Cycle(file)));
        }
        let text = fs::read_to_string(&path).map_err(io)?;
        let locate = |mut d: Diagnostic| {
            if d.source.is_none() {
                d.source = Some(file.as_path().into());
            }
            d
        };
        let source = self.lib.surface(text.into()).map_err(locate)?;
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
            .sources
            .push((root.clone(), file.as_path().into()));
        let child = self.collect(Some(id), &root, Some(&base)).map_err(locate)?;
        self.active.remove(&path);
        Ok(child)
    }
}
