//! Closed first-order recursion in a script uses the ordinary compiler.
//! A dependency on a script-only definition keeps the whole caller SCC
//! in the script elaborator. No partly resolved group reaches inference.
use super::*;
use crate::recursive::{branch::Union, graph};
use std::{collections::HashSet, rc::Rc};
mod header;
mod objects;
mod site;
use super::super::modules::{Flat, Statements};
use header::Parameter;
use objects::Object;
pub(in super::super) use objects::{Cache as ObjectCache, Objects};
use site::Site;

pub(super) type Symbols = HashMap<Rc<str>, usize>;

#[derive(Default)]
pub(in super::super) struct Library {
    pub functions: Vec<Function>,
    pub sites: Vec<Node>,
    // Logical symbols are stable while parsing. Physical addresses are
    // assigned only to roots and their closed dependencies.
    symbols: Rc<Symbols>,
    // A verified extension shares its entire declaration prefix with
    // the next snapshot. Later case groups still own their objects.
    prefix: Option<objects::Prefix>,
    objects: Vec<Option<Slot>>,
    addresses: Vec<usize>,
    // Lifted arms belong to their declaring function. Only source
    // declarations can independently require a check at module end.
    declarations: usize,
    compiled: Vec<bool>,
}

// Unavailable candidates have no slot. Linking consumes the object,
// but later lexical reads still need the same source occurrence.
struct Slot {
    object: Option<Object>,
    site: Site,
}

impl Slot {
    fn new(object: Object, site: Site) -> Self {
        Self {
            object: Some(object),
            site,
        }
    }
}

impl Library {
    // The two regions share one logical numbering. Only an extension
    // stores its declarations separately from subsequent lifted cases.
    fn prefix_len(&self) -> usize {
        self.prefix.as_ref().map_or(0, |p| p.sites.len())
    }

    fn site(&self, id: usize) -> Option<&Site> {
        if let Some(prefix) = &self.prefix
            && let Some(site) = prefix.sites.get(id)
        {
            return Some(site);
        }
        self.objects[id - self.prefix_len()]
            .as_ref()
            .map(|slot| &slot.site)
    }

    pub fn symbol(&self, name: &str, body: &Node) -> Option<usize> {
        let &id = self.symbols.get(name)?;
        (self.site(id)?.body() == body).then_some(id)
    }

    pub fn compiled_symbol(&self, name: &str, body: &Node) -> Option<usize> {
        let id = self.symbol(name, body)?;
        self.compiled[id].then_some(id)
    }

    // Names alone cannot distinguish shadows. Open only the body of
    // this exact occurrence, including after its code has been linked.
    pub fn declaration_body(&self, name: &str, item: &Node) -> Option<(Node, Option<usize>)> {
        if let Some(&id) = self.symbols.get(name)
            && let Some(site) = self.site(id)
            && site.belongs_to(item)
        {
            return Some((site.body().clone(), self.compiled[id].then_some(id)));
        }
        let body = item.last_child()?.first_child()?;
        let entry = self.compiled_symbol(name, &body);
        Some((body, entry))
    }

    pub fn activate(&mut self, symbol: usize) -> Result<usize, Diagnostic> {
        if self.addresses[symbol] == 0 {
            self.link([symbol])?;
        }
        Ok(self.addresses[symbol])
    }

    /// Keep checking unused definitions for which no open scheme was
    /// derived. Linking a second, monomorphic copy of an already checked
    /// body would identify independent dictionary instances. Executable
    /// dependencies are always linked transitively, even with a scheme.
    pub fn complete<'a>(
        &mut self,
        checked: impl Iterator<Item = &'a Node>,
    ) -> Result<(), Diagnostic> {
        if self.declarations == 0 {
            return Ok(());
        }
        let mut sites = rustc_hash::FxHashSet::default();
        sites.reserve(self.declarations);
        sites.extend(checked);
        let rest = (0..self.declarations)
            .filter(|&i| {
                self.addresses[i] == 0 && self.site(i).is_some_and(|s| !sites.contains(s.body()))
            })
            .collect::<Vec<_>>();
        self.link(rest)
    }

    // Objects::extend assigned one symbol per declaration in source
    // order. Once the old singletons have all been checked, the new
    // symbol is the only remaining candidate for module-end checking.
    pub fn complete_added<'a>(
        &mut self,
        symbol: usize,
        mut checked: impl Iterator<Item = &'a Node>,
    ) -> Result<(), Diagnostic> {
        debug_assert!(symbol < self.declarations);
        if self.addresses[symbol] == 0
            && let Some(site) = self.site(symbol)
            && !checked.any(|s| s == site.body())
        {
            self.link([symbol])?;
        }
        Ok(())
    }

    pub fn next_symbol(&self) -> usize {
        self.addresses.len()
    }

    pub fn add_case(&mut self, group: Vec<(Function, Node)>) -> Result<usize, Diagnostic> {
        let root = self.next_symbol();
        self.addresses.resize(root + group.len(), 0);
        self.objects.extend(
            group
                .into_iter()
                .map(|(f, n)| Some(Slot::new(Object::Owned(f, None), Site::Body(n)))),
        );
        self.link([root])?;
        Ok(self.addresses[root])
    }

    // Assign before descending, so back edges use the same address.
    // Each definition is moved and relocated once, even when multiple
    // script expressions import the same helper.
    fn link(&mut self, roots: impl IntoIterator<Item = usize>) -> Result<(), Diagnostic> {
        let offset = self.prefix_len();
        let mut queue = Vec::new();
        let first = self.functions.len() + 1; // zero is the initializer
        let mut activate = |id: usize, queue: &mut Vec<usize>| {
            if self.addresses[id] == 0 {
                self.addresses[id] = first + queue.len();
                queue.push(id);
            }
            self.addresses[id]
        };
        for id in roots {
            activate(id, &mut queue);
        }
        let mut cursor = 0;
        while let Some(&id) = queue.get(cursor) {
            let address = |target| activate(target, &mut queue);
            let (site, code) = if let Some(prefix) = &self.prefix
                && id < offset
            {
                (prefix.sites[id].body(), prefix.relocate(id, address))
            } else {
                let slot = self.objects[id - offset]
                    .as_mut()
                    .expect("closed dependency");
                let object = slot.object.take().expect("first activation");
                (slot.site.body(), object.relocate(address))
            };
            let f = code.ok_or_else(|| unsupported(site))?;
            self.functions.push(f);
            self.sites.push(site.clone());
            cursor += 1;
        }
        Ok(())
    }
}

impl Prelude {
    // Only the verified flat stream admits indexed statement access.
    // If the old library cannot be extended, the two ordinary passes
    // still share one complete traversal of the current file.
    pub(in super::super) fn flat_library(
        &self,
        root: &Node,
        types: &super::super::declarations::Scope,
        mut cache: Option<ObjectCache<'_>>,
    ) -> Result<(Library, Statements), Diagnostic> {
        if let Some(cache) = cache.as_mut()
            && let Some(at) = cache.fresh
            && let Some((library, next, items)) = cache.old.extend(self, types, root, at)
        {
            *cache.next = next;
            return Ok((library, Statements::Indexed(items)));
        }
        let mut items = Vec::with_capacity(root.green().children().len().div_ceil(2));
        items.extend(root.children());
        let library = self.recursive_library(|| items.iter().cloned(), types, cache)?;
        Ok((library, Statements::Ready(items)))
    }

    pub(in super::super) fn recursive_library<I: Iterator<Item = Node>>(
        &self,
        items: impl Fn() -> I,
        types: &super::super::declarations::Scope,
        cache: Option<ObjectCache<'_>>,
    ) -> Result<Library, Diagnostic> {
        let mut seen = HashSet::new();
        let mut shadowed = HashSet::new();
        let mut candidates = Vec::new();
        let mut casts = false;
        let mut aliases = false;
        let mut bindings = 0;
        for (index, item) in items()
            .filter(|n| {
                casts |= n.kind() == K::CastDeclaration;
                aliases |= super::super::aliases::declaration(n);
                n.kind() == K::BindingStatement
            })
            .enumerate()
        {
            bindings += 1;
            let cached = cache.as_ref().and_then(|cache| cache.header(index, &item));
            let checked_header = cached.is_some();
            let binding = match cached {
                Some((name, param, rhs)) => Ok((name, Some(param), rhs)),
                None => self
                    .recursive_binding(&item, types)
                    .map(|(name, p, rhs)| (Rc::<str>::from(name), p, rhs)),
            };
            let fallback;
            let name = match &binding {
                Ok((name, ..)) => Some(name),
                Err(_) => {
                    fallback = item
                        .first_child()
                        .and_then(|h| h.first_child())
                        .and_then(|p| p.first_child())
                        .and_then(|id| super::super::identifier(&id).ok())
                        .map(Rc::<str>::from);
                    fallback.as_ref()
                }
            };
            if let Some(name) = name
                && !seen.insert(name.clone())
            {
                shadowed.insert(name.clone());
            }
            if let Ok((name, Some(param), rhs)) = binding {
                candidates.push((name, param, rhs, checked_header));
            }
        }
        // The script elaborator owns implicit conversions at annotated
        // boundaries. A cast may be declared after its use.
        candidates
            .retain(|(name, param, ..)| !shadowed.contains(name) && !(casts && param.annotated()));
        if candidates.is_empty() {
            return Ok(Library::default());
        }
        // The prelude is fixed for an editor. Local aliases change
        // annotation resolution before the ordinary module link.
        let mut edits = cache
            .filter(|_| !aliases)
            .map(|cache| cache.start(&candidates));
        let mut symbols: Symbols = candidates
            .iter()
            .enumerate()
            .map(|(i, (name, ..))| (name.clone(), i))
            .collect();
        let methods = methods::Methods::default();
        let mut scope = function_scope(self, types, &symbols, &methods);
        let mut bodies = Vec::with_capacity(candidates.len());
        let mut sites = Vec::with_capacity(candidates.len());
        for (i, (name, param, rhs, checked_header)) in candidates.into_iter().enumerate() {
            if let Some(hit) = edits
                .as_mut()
                .and_then(|e| e.load(i, &param, &rhs, checked_header))
            {
                sites.push((Some(name), rhs));
                bodies.push(Some(hit));
                continue;
            }
            let key = edits.as_ref().map(|_| param.clone());
            let offset = scope.lifted.len();
            let body = match scope.function(param.name, &rhs) {
                Ok(mut f) => {
                    if let Some(ty) = param.output {
                        f.body = Expr::Ascribe(ty, Box::new(f.body));
                    }
                    Some(f)
                }
                // A missing integer or Boolean arm is a source error,
                // including in an unused declaration.
                Err(e) if e.cause == Cause::NonExhaustiveCase => return Err(e),
                Err(_) => None,
            };
            if body.is_none() {
                scope.lifted.truncate(offset);
            }
            scope.locals.clear();
            scope.labels.clear();
            scope.layouts.clear();
            sites.push((Some(name), rhs));
            bodies.push(body.map(|f| {
                if scope.lifted.len() == offset
                    && let (Some(e), Some(key)) = (&mut edits, key)
                {
                    e.save(i, key, &sites[i].1, f)
                } else {
                    Object::Owned(f, param.input)
                }
            }));
        }
        // Nested case collections have their own addresses. Include them
        // in the same graph before identifying closed recursive components.
        let base = scope.base;
        for lifted in scope.lifted {
            let (body, site) = lifted.expect("completed lifted body");
            sites.push((None, site));
            bodies.push(Some(Object::Owned(body, None)));
        }
        let mut edges = vec![objects::Targets::new(); bodies.len()];
        for (i, body) in bodies.iter_mut().enumerate() {
            if let Some(f) = body
                && !f.dependencies(&mut edges[i])
            {
                *body = None;
            }
        }
        let unavailable = bodies
            .iter()
            .enumerate()
            .filter_map(|(i, b)| b.is_none().then_some(i));
        let parts = graph::partition(&edges, unavailable);
        let mut library = Library {
            objects: Vec::with_capacity(sites.len()),
            ..Library::default()
        };
        let mut roots = Vec::new();
        for (i, (name, site)) in sites.into_iter().enumerate() {
            let group = parts.index[i];
            if parts.safe[group] {
                if name.is_some() {
                    // Keep the owner of a nested case, even when only
                    // the lifted declaration calls itself.
                    if edges[i].iter().any(|&j| j >= base) {
                        roots.push(i);
                    }
                }
                if parts.members[group].len() > 1 || edges[i].contains(&i) {
                    roots.push(i);
                }
                library.objects.push(Some(Slot::new(
                    bodies[i].take().expect("closed"),
                    Site::Body(site),
                )));
            } else {
                if let Some(name) = name {
                    symbols.remove(&name);
                }
                library.objects.push(None);
            }
        }
        library.addresses = vec![0; library.objects.len()];
        // Determine the same set of first-order callees, but link a
        // body only on use. Recursion by itself is not a concrete use
        // of the dictionaries in its generalized scheme (§6.3).
        library.symbols = Rc::new(symbols);
        library.declarations = base;
        library.compiled = vec![false; edges.len()];
        while let Some(i) = roots.pop() {
            if !std::mem::replace(&mut library.compiled[i], true) {
                roots.extend_from_slice(&edges[i]);
            }
        }
        if let Some(edit) = &mut edits {
            edit.remember(bindings, &library.compiled, &library.symbols);
        }
        Ok(library)
    }
}

fn function_scope<'a, A>(
    lib: &'a Prelude,
    types: &'a super::super::declarations::Scope,
    symbols: &'a Symbols,
    methods: &'a methods::Methods,
) -> Scope<'a, A> {
    Scope {
        lib,
        types,
        layouts: HashMap::new(),
        lifted: Vec::new(),
        base: symbols.len(),
        methods,
        read_action: condition::scalar_block,
        order: None,
        names: HashMap::new(),
        functions: Some(symbols),
        locals: Vec::new(),
        labels: Vec::new(),
        external: None,
    }
}

// The same walk identifies scalar dependencies and relocates their calls.
fn calls(f: &mut Function, mut input: Option<Union>, mut visit: impl FnMut(&mut usize)) -> bool {
    let mut stack = vec![&mut f.body];
    stack.extend(&mut f.bindings);
    while let Some(e) = stack.pop() {
        match e {
            // Every Read(0) constrains the same immutable argument. At
            // link time attach one exact (non-widening) ascription to
            // an existing read, including reads inside unexecuted arms.
            Expr::Read(0) => {
                if let Some(ty) = input.take() {
                    *e = Expr::Ascribe(ty, Box::new(Expr::Read(0)));
                }
            }
            Expr::Literal(_) | Expr::Read(_) | Expr::Capture(_) => (),
            Expr::Call(i, x) => {
                visit(i);
                stack.push(x);
            }
            Expr::Binary(_, a, b) | Expr::Numeric(_, _, a, b) => {
                stack.push(a);
                stack.push(b);
            }
            Expr::Branch(c, a, b) => {
                stack.push(c);
                stack.push(a);
                stack.push(b);
            }
            Expr::Select(rows, fallback) => {
                stack.push(fallback);
                for (test, body) in rows {
                    stack.push(test);
                    stack.push(body);
                }
            }
            Expr::Abort(a)
            | Expr::Format(_, a)
            | Expr::Display(a)
            | Expr::Ascribe(_, a)
            | Expr::Index(_, a) => stack.push(a),
            Expr::CapturedIndex(..) | Expr::Action(_) | Expr::Case(..) | Expr::Make(..) => {
                return false;
            }
        }
    }
    if let Some(ty) = input {
        // Even a discarded argument has to satisfy the signature.
        f.bindings.push(Expr::Ascribe(ty, Box::new(Expr::Read(0))));
    }
    true
}
