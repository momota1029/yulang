//! One lowering of the checked surface. The lexical table is a stack
//! per spelling. Closure conversion relays a captured value through each
//! intervening function, never through an activation's Rust address.
use super::super::{
    K, acts, children, condition, expressions, identifier, one, plain_identifier, tokens,
    unsupported,
};
use super::*;
use crate::effect::nominal::syntax::{
    format, list, message,
    operators::Infix,
    script::{lambda, parameter_pattern, text},
};
use rustc_hash::FxHashMap;

mod application;
mod bindings;
mod consume;
mod control;
use control::Control;
mod conversion;
mod debug_info;
mod dictionaries;
mod effects;
mod equality;
mod errors;
mod exits;
mod expr;
mod library;
mod members;
mod numbers;
mod patterns;
use patterns::Miss;
mod primitives;
mod products;
mod references;
mod requests;
mod variants;

pub(super) fn script(
    lib: &Prelude,
    root: &Node,
    source: Source<'_>,
    facts: &Facts,
    catalog: Option<&Catalog>,
    debug: Option<&mut debug::Symbols>,
) -> Check<Program> {
    // Decide before running any user code. Step supports built-in
    // cursors and projections, never an arbitrary traversal body.
    if let Some(site) = &facts.dynamic_traversal {
        return Err(unsupported(site));
    }
    let mut c = Compiler {
        debug,
        lib,
        root,
        facts,
        catalog,
        bundled: source.bundled,
        annotation_link: source.annotation_link,
        namespace: None,
        declarations: source.declarations,
        pending: Default::default(),
        terminals: FxHashMap::default(),
        answers: None,
        sites: Default::default(),
        marker: None,
        library: library::Imports::default(),
        p: Program::default(),
        members: members::Members::default(),
        dictionaries: dictionaries::Dictionaries::default(),
        references: references::Methods::default(),
        names: FxHashMap::default(),
        bound: Vec::new(),
        scopes: vec![Scope::default()],
        operations: FxHashMap::default(),
        errors: errors::Errors::default(),
        families: FxHashMap::default(),
        labels: FxHashMap::default(),
        constructors: FxHashMap::default(),
        variants: FxHashMap::default(),
        control: FxHashMap::default(),
        retries: Vec::new(),
        fields: rustc_hash::FxHashSet::default(),
        projections: Vec::new(),
        edges: Vec::new(),
        loops: Vec::new(),
        views: conversion::Views::default(),
        top: 0,
    };
    c.file_declarations()?;
    c.ordered_declarations()?;
    c.module(root, source)?;
    c.emit(Instr::End);
    c.library_bodies()?;
    c.collection_equality()?;
    c.constructor_bodies()?;
    c.members.validate(root, facts)?;
    if c.sites.len() != facts.hosts.len() {
        // A synthetic or otherwise unaccounted application could
        // produce a diagnostic at the wrong site. Decline before I/O.
        return Err(unsupported(root));
    }
    c.views.solve(&mut c.p);
    for (key, site) in c.projections {
        // A reference to an accessor such as map::size need not bring the
        // constructor into the program. Accept its private fields only
        // against the checked layout in their own module.
        if !c.fields.contains(&key) && !c.bundled.local_library_field(&facts.shapes, &key, &site) {
            return Err(unsupported(&site));
        }
    }
    // The source depth budget counts recursive entries, including the
    // first entry and tail calls. Non-recursive wrappers, such as an
    // internal thunk, have no charge in the closed scalar fragment.
    let components = crate::recursive::graph::partition(&c.edges, std::iter::empty());
    for (i, fun) in c.p.functions.iter_mut().enumerate() {
        let group = &components.members[components.index[i]];
        fun.group = components.index[i];
        // A delayed handler is a control delimiter. Reinstalling it
        // does not consume a closed scalar recursion level.
        fun.charged =
            fun.arity > 0 && fun.delayed == 0 && (group.len() > 1 || c.edges[i].contains(&i));
    }
    c.p.family_count = c.families.len();
    // The code is closed. A row covering the complete set of possible
    // request parents cannot mask a handler anywhere in this program.
    let active =
        c.p.parents
            .iter()
            .copied()
            .collect::<rustc_hash::FxHashSet<_>>();
    for perm in &mut c.p.permissions {
        if let Permission::Only(ids) = perm
            && ids.len() >= active.len()
            && active.iter().all(|id| ids.contains(id))
        {
            *perm = Permission::Glob;
        }
    }
    // Keep the original return stack, register contents and loop visits
    // for the source debugger. The raw calls also handle primitives.
    if c.debug.is_some() {
        return Ok(c.p.link());
    }
    exits::propagate(&mut c.p);
    primitives::select(&mut c.p);
    linear::select(&mut c.p);
    columns::select(&mut c.p, c.loops);
    consume::mark(&mut c.p);
    Ok(c.p.link())
}

struct Compiler<'a> {
    debug: Option<&'a mut debug::Symbols>,
    lib: &'a Prelude,
    root: &'a Node,
    facts: &'a Facts,
    catalog: Option<&'a Catalog>,
    bundled: &'a text::Modules,
    annotation_link: Option<&'a Link>,
    namespace: Option<(&'a Link, Option<usize>)>,
    declarations: super::super::Declarations<'a>,
    pending: bindings::Pending,
    terminals: FxHashMap<usize, usize>,
    answers: Option<Arc<terminal::Answers>>,
    sites: rustc_hash::FxHashSet<Node>,
    marker: Option<(Node, Binding)>,
    members: members::Members,
    dictionaries: dictionaries::Dictionaries,
    references: references::Methods,
    library: library::Imports,
    p: Program,
    names: FxHashMap<String, Vec<Binding>>,
    bound: Vec<String>,
    scopes: Vec<Scope>,
    errors: errors::Errors,
    operations: FxHashMap<String, FxHashMap<String, usize>>,
    families: FxHashMap<String, u64>,
    labels: FxHashMap<String, u32>,
    constructors: FxHashMap<String, u32>,
    variants: FxHashMap<String, FxHashMap<String, bool>>,
    control: FxHashMap<Control, usize>,
    retries: Vec<(String, usize, usize)>,
    top: u32,
    edges: Vec<Vec<usize>>,
    loops: Vec<(usize, columns::Loop)>,
    views: conversion::Views,
    fields: rustc_hash::FxHashSet<String>,
    projections: Vec<(String, Node)>,
}

#[derive(Default)]
struct Scope {
    point: Option<usize>,
    up: Vec<Src>,
    // The next member inherits the prefix allocated for earlier members.
    siblings: Option<Vec<Src>>,
    function: Option<usize>,
    forces: usize,
    numbers: Option<Box<numbers::Numbers>>,
}

#[derive(Clone, Copy)]
enum Access {
    Value,
    LocalFunction(u32),
    Force(Option<u32>),
}

#[derive(Clone, Copy)]
enum Binding {
    Bound {
        src: Src,
        level: usize,
        access: Access,
    },
    Unopened(usize),
    LinkedAlias(usize),
    UnusedLocal,
}

impl Binding {
    fn immediate(&self) -> bool {
        match self {
            Self::Unopened(_) => true,
            Self::UnusedLocal | Self::LinkedAlias(_) => false,
            Self::Bound { src, access, .. } => {
                matches!(access, Access::Value | Access::LocalFunction(_))
                    && !matches!(src, Src::Global(_))
            }
        }
    }

    fn global_slot(&self) -> bool {
        matches!(
            self,
            Self::Bound {
                src: Src::Global(_),
                ..
            }
        )
    }
}

impl Compiler<'_> {
    fn emit(&mut self, op: Instr) -> usize {
        if let Instr::Publish(slot, Src::Global(source)) = op {
            self.views.alias(slot, source);
        }
        let i = self.p.code.len();
        if let Some(debug) = &mut self.debug
            && matches!(
                op,
                Instr::Call { .. } | Instr::Argument(..) | Instr::Binary(..)
            )
            && let Some(point) = self.scopes.last().unwrap().point
        {
            debug.callers.insert(i + 1, point);
        }
        self.p.code.push(op);
        i
    }

    fn patch(&mut self, site: usize) {
        let pc = self.p.code.len();
        match &mut self.p.code[site] {
            Instr::Jump(next)
            | Instr::ListCase(_, _, _, next)
            | Instr::Unless(_, next)
            | Instr::Case(_, _, next)
            | Instr::Step(_, _, _, next)
            | Instr::StepFields(_, _, _, next) => *next = pc,
            _ => unreachable!("not a branch"),
        }
    }

    fn produce(&mut self, dst: u32, op: Instr) -> Src {
        self.emit(op);
        self.top = dst + 1;
        Src::Local(dst)
    }

    fn place(&mut self, dst: u32, x: Src) -> Src {
        if x == Src::Local(dst) && self.top == dst + 1 {
            return x;
        }
        self.produce(dst, Instr::Copy(dst, x))
    }

    fn project(&mut self, dst: u32, src: Src, projection: Projection) -> Src {
        let i = self.p.projections.len() as u32;
        self.p.projections.push(projection);
        self.produce(dst, Instr::Project(dst, src, i))
    }

    fn args(&mut self, xs: &[Src]) -> Args {
        let span = Args {
            first: self.p.operands.len() as u32,
            count: xs.len() as u32,
        };
        self.p.operands.extend_from_slice(xs);
        span
    }

    fn constant(&mut self, value: Value) -> Src {
        if let Value::Num(n) = &value
            && let Ok(i) = i32::try_from(n)
        {
            return Src::Small(i);
        }
        let i = self.p.constants.len();
        self.p.constants.push(value);
        Src::Const(i as u32)
    }

    fn bind(&mut self, name: &str, src: Src) {
        self.bind_with(name, src, Access::Value)
    }

    fn bind_with(&mut self, name: &str, src: Src, access: Access) {
        self.bind_at(name, src, access, self.scopes.len() - 1)
    }

    fn bind_at(&mut self, name: &str, src: Src, access: Access, level: usize) {
        self.bind_name(name, Binding::Bound { src, level, access });
    }

    fn bind_name(&mut self, name: &str, binding: Binding) {
        if name == "_" {
            return;
        }
        if self.debug.is_some() {
            self.record_binding(name, binding);
        }
        self.bound.push(name.into());
        self.names.entry(name.into()).or_default().push(binding);
    }

    fn bind_function(&mut self, name: &str, src: Src, id: u32) {
        self.bind_with(name, src, Access::LocalFunction(id));
    }

    fn close(&mut self, old: usize) {
        if let Some(debug) = &mut self.debug {
            debug.active.truncate(old);
        }
        while self.bound.len() > old {
            let name = self.bound.pop().unwrap();
            let entries = self.names.get_mut(&name).unwrap();
            entries.pop();
            if entries.is_empty() {
                self.names.remove(&name);
            }
        }
    }

    fn dependency(&mut self, id: u32) {
        if let Some(owner) = self.scopes.last().and_then(|s| s.function) {
            self.edges[owner].push(id as usize);
        }
    }

    fn read(&mut self, name: &str, site: &Node) -> Check<Src> {
        Ok(self.named(name, site)?.0)
    }

    // Resolve the entry together with its immutable binding. A
    // physical register may carry a different closure after a join.
    fn named(&mut self, name: &str, site: &Node) -> Check<(Src, Option<usize>)> {
        let marker = self
            .marker
            .as_ref()
            .filter(|(node, _)| node == site)
            .map(|(_, binding)| binding);
        let Some(&binding) = marker.or_else(|| self.names.get(name).and_then(|xs| xs.last()))
        else {
            return match name {
                "true" => Ok(Src::Bit(true)),
                "false" => Ok(Src::Bit(false)),
                _ if let Some(op) = Builtin::lookup(name) => self.builtin(op),
                _ => Err(unsupported(site)),
            }
            .map(|x| (x, None));
        };
        let (mut src, level, access) = match binding {
            Binding::Bound { src, level, access } => (src, level, access),
            Binding::UnusedLocal => return Err(unsupported(site)),
            Binding::LinkedAlias(i) => (self.read_alias(i, site)?, 0, Access::Value),
            Binding::Unopened(index) => {
                let src = self.open_global(name, index, site)?;
                (src, 0, Access::Value)
            }
        };
        if let Src::Function(id) | Src::Peer(id) = src {
            self.dependency(id)
        } else if src == Src::Local(0)
            && let Some(id) = self.scopes[level].function
        {
            self.dependency(id as u32)
        }
        let mut known = match access {
            Access::LocalFunction(id)
                if level + 1 == self.scopes.len() && matches!(src, Src::Local(_)) =>
            {
                Some(id)
            }
            _ => None,
        };
        src = self.capture(src, level);
        if let Src::Function(id) = src {
            src = self.specialize(src, site);
            if self.dictionaries.required.contains(&id) {
                if src != Src::Function(id) {
                    return Err(unsupported(site));
                }
                src = self.dictionary_entry(site, Some(id))?;
            } else if matches!(src, Src::Local(_)) {
                // Width evidence leaves the parameter list intact.
                known = Some(id);
            }
        } else if !self.p.widths.is_empty() && !matches!(access, Access::Force(_)) {
            src = self.specialize(src, site);
        }
        if let Access::Force(conversion) = access {
            self.scopes[level].forces += 1;
            let dst = self.top;
            src = self.call(dst, src, &[]);
            if let Some(id) = conversion {
                src = self.produce(dst, Instr::Cast(dst, src, id));
            }
        }
        let known = known.filter(|&id| {
            let f = &self.p.functions[id as usize];
            f.delayed | f.records == 0 && f.next.is_none() && f.lists.is_empty()
        });
        Ok((src, known.map(|id| id as usize)))
    }

    fn capture(&mut self, mut src: Src, level: usize) -> Src {
        if matches!(
            src,
            Src::Local(_) | Src::Up(_) | Src::Shot(_) | Src::CapturedShot(_) | Src::Peer(_)
        ) {
            for scope in &mut self.scopes[level + 1..] {
                let i = scope.up.iter().position(|&x| x == src).unwrap_or_else(|| {
                    scope.up.push(src);
                    scope.up.len() - 1
                });
                src = if matches!(src, Src::Shot(_) | Src::CapturedShot(_)) {
                    Src::CapturedShot(i as u32)
                } else {
                    Src::Up(i as u32)
                };
            }
        }
        src
    }

    fn call(&mut self, dest: u32, function: Src, xs: &[Src]) -> Src {
        if let Src::Constructor(tag) = function
            && let &[x] = xs
        {
            return self.produce(dest, Instr::Tag(dest, tag, Some(x)));
        }
        if let Src::Operation(key) = function
            && let &[payload] = xs
        {
            return self.produce(dest, Instr::Send(dest, key as usize, payload));
        }
        if let Src::Function(id) = function {
            for (i, shape) in &self.p.functions[id as usize].lists {
                if let Some(&x) = xs.get(*i) {
                    self.views.demand(x, shape, &self.p.code);
                }
            }
        }
        let args = self.args(xs);
        self.produce(
            dest,
            Instr::Call {
                dest,
                function,
                args,
                tail: false,
                edge: Edge::Ordinary,
            },
        )
    }
}
