//! Resolve first-order source into the shared interval and stack compiler.
//! The closed entry is function zero, with an unused argument.
use super::{Cause, Diagnostic, K, Node, Prelude, error, expressions::strip, one, unsupported};
use crate::{
    mono,
    recursive::branch::{
        Binding, Consumer, Expr, Function, Program, Value,
        cases::{Layout, Plan},
    },
};
use std::{collections::HashMap, sync::Arc};

mod annotations;
pub(super) mod condition;
pub(super) mod decision;
mod dispatch;
mod expression;
mod initialization;
mod instances;
mod lists;
mod methods;
mod producers;
pub(super) mod recursion;

use super::script::{
    console::{Console, Observation, relocate},
    exports::{self, Projection},
};
use annotations::{Annotation, inconsistent};

type Draft = Expr<Box<methods::Pending>>;
struct Parsed<A> {
    functions: Vec<Function<A>>,
    sites: Vec<Node>,
    export: Option<Export>,
    captures: Vec<Binding>,
    initializers: Vec<Node>,
    roots: Vec<Observation>,
    exposed: Vec<(String, Projection)>,
}

struct Compiled {
    program: Program,
    export: Option<Export>,
    roots: Vec<Observation>,
    exposed: Vec<(String, Projection)>,
}

#[derive(Clone, Copy)]
enum Entry<'a> {
    Closed,
    Consumer,
    Script(
        Option<&'a super::modules::Link>,
        &'a super::aliases::Aliases,
        bool,
    ),
}

impl<'a> Entry<'a> {
    fn position(self, position: usize) -> Option<super::modules::At<'a>> {
        if let Self::Script(Some(link), ..) = self {
            Some(link.at(position))
        } else {
            None
        }
    }

    fn build(
        self,
        functions: Vec<Function>,
        captures: &[Binding],
        sites: &[Node],
        initializers: &[Node],
    ) -> Result<Program, Diagnostic> {
        if !matches!(self, Self::Script(..)) {
            return Program::closed(functions, captures, Default::default())
                .map_err(|d| error(&sites[d.function], Cause::Branch(d.error)));
        }
        let public = functions.len();
        Program::module(functions, captures).map_err(|d| {
            let site = if d.function < public {
                &sites[d.function]
            } else {
                initializers.get(d.function - public).unwrap_or(&sites[0])
            };
            let cause = if (d.function == 0 || d.function >= public)
                && d.error == crate::recursive::branch::Error::Inconsistent
            {
                Cause::InconsistentTypes
            } else {
                Cause::Branch(d.error)
            };
            let d = error(site, cause);
            match self {
                Self::Script(Some(link), ..) => link.locate(site, d),
                _ => d,
            }
        })
    }

    fn first_function(self) -> usize {
        usize::from(!matches!(self, Self::Consumer))
    }
}

struct Export {
    site: Node,
    plan: Arc<Plan>,
    layout: Arc<Layout>,
}
type ReadAction<A> = fn(&mut Scope<'_, A>, &Node) -> Result<Expr<A>, Diagnostic>;

impl Prelude {
    /// Infer all declarations, including unused functions. The last
    /// expression runs after the ordered computed bindings.
    pub fn compile_program(&self, text: Arc<str>) -> Result<Program, Diagnostic> {
        self.compile_program_with_fuel(text, 65_536)
    }

    /// The per-action VM step budget is independent of call depth.
    pub fn compile_program_with_fuel(
        &self,
        text: Arc<str>,
        fuel: usize,
    ) -> Result<Program, Diagnostic> {
        self.prepare_program(self.parse(text)?, fuel, Entry::Closed)
            .map(|c| c.program)
    }

    /// Compile a library ending with the name of a unary enum consumer.
    /// Top-level computed initializers require an executable entry and
    /// are rejected here. Literal and function declarations are allowed.
    pub fn compile_consumer(&self, text: Arc<str>) -> Result<Consumer, Diagnostic> {
        let Compiled {
            program, export, ..
        } = self.prepare_program(self.parse(text)?, 65_536, Entry::Consumer)?;
        let e = export.expect("consumer mode resolves the exported name");
        program
            .into_consumer(e.layout, &e.plan)
            .map_err(|cause| error(&e.site, Cause::Branch(cause)))
    }

    // A script has zero or more observations interleaved with declarations.
    // Keep their actual positions for both initialization checking and codegen.
    pub(super) fn ordered_program(
        &self,
        root: &Node,
        link: Option<&super::modules::Link>,
        aliases: &super::aliases::Aliases,
        report: Option<&mut exports::Types>,
        schemes: &mut Vec<(String, Arc<super::script::Scheme>)>,
    ) -> Result<(Program, Vec<Observation>), Diagnostic> {
        if link.is_some_and(|l| !l.libraries.is_empty()) {
            return Err(unsupported(root));
        }
        if let Some(action) = link.and_then(|l| l.first_action.as_ref().or(l.headers.first())) {
            return Err(unsupported(action));
        }
        let c = self.prepare_program(
            root.clone(),
            65_536,
            Entry::Script(link, aliases, report.is_some()),
        )?;
        for (label, projection) in &c.exposed {
            if let Projection::Open(s) = projection {
                schemes.push((label.clone(), s.clone()));
            }
        }
        if let Some(report) = report {
            exports::finish(report, c.exposed, &c.program);
        }
        Ok((c.program, c.roots))
    }

    fn prepare_program(
        &self,
        root: Node,
        fuel: usize,
        entry: Entry<'_>,
    ) -> Result<Compiled, Diagnostic> {
        let linked = entry.position(0).map(|at| at.link);
        let mut items = super::modules::Link::stream(linked, &root)
            .filter(|item| !super::aliases::declaration(item))
            .peekable();
        let mut types = super::declarations::Scope::child(self.exports.clone());
        types.aliases = match entry {
            Entry::Script(_, aliases, _) => aliases.clone(),
            _ => super::aliases::Aliases::collect(&root)?,
        };
        while let Some(item) =
            items.next_if(|n| matches!(n.kind(), K::EnumDeclaration | K::UseDeclaration))
        {
            if matches!(entry, Entry::Script(..)) && item.kind() == K::UseDeclaration {
                match super::declarations::glob(&item)?.as_str() {
                    path if self.already_open(path) => continue,
                    "std::control::flow" => continue,
                    "std::control::junction" => return Err(unsupported(&item)),
                    _ => {}
                }
            }
            types.declare(&item)?;
        }
        let method_decl = |n: &Node| {
            matches!(
                n.kind(),
                K::ActDeclaration | K::RoleDeclaration | K::ImplDeclaration
            )
        };
        if !items.peek().is_some_and(method_decl) {
            // Directly construct closed expressions on the scalar path.
            let Parsed {
                mut functions,
                mut sites,
                export,
                captures,
                initializers,
                roots,
                mut exposed,
            } = self.functions(
                entry,
                &root,
                items,
                &types,
                &methods::Methods::default(),
                condition::scalar_block,
            )?;
            if matches!(entry, Entry::Script(..)) {
                instances::specialize(&mut functions, &mut sites, &mut exposed);
            }
            let program = entry.build(functions, &captures, &sites, &initializers)?;
            for (_, projection) in &mut exposed {
                projection.open_nominal(&types, &program);
            }
            return Ok(Compiled {
                program,
                export,
                roots,
                exposed,
            });
        }
        let methods = methods::Methods::collect(
            self,
            &types,
            std::iter::from_fn(|| items.next_if(method_decl)),
        )?;
        let Parsed {
            functions,
            sites,
            export,
            captures,
            initializers,
            roots,
            exposed,
        } = self.functions(entry, &root, items, &types, &methods, |scope, site| {
            methods::Methods::expression(scope.methods, scope, site)
        })?;
        Ok(Compiled {
            program: producers::compile(
                entry,
                export.as_ref(),
                functions,
                sites,
                &methods,
                fuel,
                (&captures, &initializers),
            )?,
            export,
            roots,
            exposed,
        })
    }

    fn functions<A>(
        &self,
        entry: Entry<'_>,
        root: &Node,
        mut items: std::iter::Peekable<impl Iterator<Item = Node>>,
        types: &super::declarations::Scope,
        methods: &methods::Methods,
        read_action: ReadAction<A>,
    ) -> Result<Parsed<A>, Diagnostic> {
        let mut names = HashMap::new();
        let mut lines = Vec::new();
        let inspect = matches!(entry, Entry::Script(_, _, true));
        let mut public = Vec::new();
        let mut next = entry.first_function();
        let mut has_list_targets = false;
        let mut computed = false;
        let mut empty_builder = false;
        let script = matches!(entry, Entry::Script(..));
        while let Some(binding) = items
            .next_if(|n| n.kind() == K::BindingStatement || script && n.kind() == K::OperatorChain)
        {
            if binding.kind() == K::OperatorChain {
                lines.push((
                    Name::Later(lines.len()),
                    String::new(),
                    Body::Observe(binding),
                ));
                continue;
            }
            let (name, mut params, rhs) = self.binding_parts(&binding, types)?;
            let (param, annotation) = match params.next() {
                Some(a) if a.kind() == K::PatternTypeAnnotation => {
                    let ann = Annotation::read(types, &a)?;
                    has_list_targets |= matches!(ann, Annotation::List(_));
                    (None, Some(ann))
                }
                Some(p) => (Some(types.binding(&p)?.unwrap_or_default()), None),
                None => (None, None),
            };
            if let Some(extra) = params.next() {
                // A curried definition belongs to the closure elaborator.
                return Err(if script {
                    unsupported(&extra)
                } else {
                    error(&extra, Cause::Arity)
                });
            }
            let at = entry.position(lines.len());
            let label = (inspect || script && param.is_some())
                .then(|| exports::public_name(&binding, &name, at))
                .flatten();
            let name = at.map_or(name, |at| at.key());
            if let Some(label) = label {
                public.push((lines.len(), name.clone(), label));
            }
            let rhs = strip(&rhs)?;
            let (initial, body) = if let Some(param) = param {
                if one(&rhs, K::ListExpression).is_ok() {
                    let f = self.list_template(&rhs, &param)?;
                    empty_builder |= f.values.is_empty();
                    (Name::Builder(f), Body::Builder)
                } else if let Some((consumer, arms)) = dispatch::resolve(types, &param, &rhs, next)?
                {
                    next += arms.len();
                    (Name::Consumer(consumer), Body::Arms(param, arms))
                } else {
                    next += 1;
                    (Name::Function(next - 1), Body::Function(param, rhs))
                }
            } else {
                let value = if one(&rhs, K::ListExpression)
                    .is_ok_and(|xs| xs.children().next().is_none())
                {
                    Name::List(lists::Operand::empty(annotation, &rhs)?)
                } else if let Some(v) = self.forward(&rhs)? {
                    let v = match annotation {
                        None => v,
                        Some(Annotation::Scalar(ty)) if ty.downward().contains(v.kind()) => {
                            match ty.widening() {
                                None => v,
                                Some(to) => v.convert(to).ok_or_else(|| inconsistent(&rhs))?,
                            }
                        }
                        _ if script => return Err(error(&rhs, Cause::InconsistentTypes)),
                        _ => return Err(inconsistent(&rhs)),
                    };
                    Name::Literal(v)
                } else {
                    computed = true;
                    Name::Later(lines.len())
                };
                (value, Body::Value(rhs, annotation))
            };
            names.entry(name.clone()).or_insert_with(|| initial.clone());
            lines.push((initial, name, body));
        }
        let result = if script {
            root.clone()
        } else {
            items
                .next()
                .filter(|n| n.kind() == K::OperatorChain)
                .ok_or_else(|| unsupported(root))?
        };
        if let Some(extra) = items.next() {
            return Err(unsupported(&extra));
        }

        if has_list_targets {
            annotations::route(&mut lines)?;
        }

        if computed && empty_builder {
            initialization::prepare_empty(&mut names, &lines)?;
        }
        let mut functions = Vec::with_capacity(next);
        let mut bindings = Vec::new();
        let mut sites = Vec::with_capacity(next);
        let mut roots = Vec::new();
        let mut initializers = Vec::new();
        let mut console = Console::default();
        if !matches!(entry, Entry::Consumer) {
            sites.push(result.clone());
        }
        let mut scope = Scope {
            at: None,
            lib: self,
            types,
            layouts: HashMap::new(),
            lifted: Vec::new(),
            base: next,
            methods,
            read_action,
            order: computed.then(|| initialization::Order::new(next, lines.len())),
            names,
            locals: Vec::new(),
            labels: Vec::new(),
            external: None,
        };
        let mut public = public.into_iter().peekable();
        let mut exposed = Vec::new();
        for (position, (initial, name, body)) in lines.into_iter().enumerate() {
            scope.at = entry.position(position);
            if let Some(order) = &mut scope.order {
                order.begin(&initial, position);
            }
            match body {
                Body::Observe(rhs) => {
                    let rhs = strip(&rhs)?;
                    if let Some((arg, template)) = console.output(self, types, &rhs, |name| {
                        scope.names.contains_key(name)
                            || scope
                                .at
                                .is_some_and(|at| !matches!(at.lookup(name, &rhs), Ok(None)))
                    })? {
                        let value = scope.result_expr(&arg, &mut bindings)?;
                        bindings.push(value);
                        let base = bindings.len();
                        for expr in template {
                            bindings.push(relocate(expr, base, &rhs)?);
                        }
                        roots.push(Observation::Write(bindings.len() - 1));
                    } else {
                        let value = scope.result_expr(&rhs, &mut bindings)?;
                        roots.push(Observation::Root(bindings.len()));
                        bindings.push(value);
                    }
                    initializers.resize(bindings.len(), rhs);
                }
                Body::Function(param, rhs) => {
                    scope.names.insert(name, initial);
                    functions.push(scope.function(param, &rhs)?);
                    sites.push(rhs);
                }
                Body::Arms(subject, arms) => {
                    scope.names.insert(name, initial);
                    scope.locals.push(vec![subject]);
                    for (binder, rhs) in arms {
                        functions.push(scope.function(binder.unwrap_or_default(), &rhs)?);
                        sites.push(rhs);
                    }
                    scope.locals.pop();
                }
                Body::Builder => {
                    scope.names.insert(name, initial);
                }
                Body::Value(..) if matches!(initial, Name::Literal(_) | Name::List(_)) => {
                    scope.names.insert(name, initial);
                }
                Body::Value(rhs, annotation) => {
                    if matches!(entry, Entry::Consumer) {
                        return Err(unsupported(&rhs));
                    }
                    let bound = scope.bind_value(&rhs, &mut bindings, annotation, position)?;
                    if let Some(order) = &mut scope.order {
                        order.publish(position, &bound);
                    }
                    if script {
                        initializers.resize(bindings.len(), rhs);
                    }
                    scope.names.insert(name, bound);
                }
            }
            if let Some((_, key, label)) = public.next_if(|(at, _, _)| *at == position) {
                let projection = match scope.names.get(&key) {
                    Some(Name::Function(i)) => Projection::Function(*i),
                    Some(Name::Consumer(plan)) => Projection::Consumer(plan.clone()),
                    Some(Name::Literal(v)) => Projection::Scalar(v.kind()),
                    Some(Name::Slot(i, _)) => Projection::Slot(*i),
                    _ => Projection::Unknown,
                };
                exposed.push((label, projection));
            }
        }
        if let Some(order) = &mut scope.order {
            order.result();
        }
        let export = match entry {
            Entry::Script(..) => {
                functions.insert(
                    0,
                    Function {
                        bindings,
                        body: Expr::Literal(Value::Bit(false)),
                    },
                );
                None
            }
            Entry::Closed => {
                let body = scope.result_expr(&strip(&result)?, &mut bindings)?;
                functions.insert(0, Function { bindings, body });
                None
            }
            Entry::Consumer => {
                let name = one(&strip(&result)?, K::IdentifierExpression)?;
                let Name::Consumer(plan) = scope.resolve(&name)? else {
                    return Err(unsupported(&name));
                };
                Some(Export {
                    site: name,
                    layout: scope.layout(plan.owner()),
                    plan,
                })
            }
        };
        for def in scope.lifted {
            let (f, site) = def.expect("all case arms were lowered");
            functions.push(f);
            sites.push(site);
        }
        let captures = scope
            .order
            .map(initialization::Order::check)
            .transpose()?
            .unwrap_or_default();
        Ok(Parsed {
            functions,
            sites,
            export,
            captures,
            initializers,
            roots,
            exposed,
        })
    }

    pub(super) fn forward(&self, rhs: &Node) -> Result<Option<Value>, Diagnostic> {
        if rhs
            .children()
            .next()
            .is_some_and(|x| x.kind() == K::PrefixOperatorUse)
        {
            return Ok(None);
        }
        if let Ok(node) = one(rhs, K::FloatLiteral) {
            return Ok(Some(Value::float(super::list::float(&node)?)));
        }
        if let Ok(node) = one(rhs, K::StringLiteral) {
            if node.children().any(|x| x.kind() == K::StringInterpolation) {
                return Ok(None);
            }
            let text = super::plain_string(&node).map_err(|n| unsupported(&n))?;
            return Ok(Some(Value::Text(text)));
        }
        Ok(self.literal(rhs)?.map(convert))
    }
}

fn convert(v: mono::Value) -> Value {
    match v {
        mono::Value::Bit(b) => Value::Bit(b),
        mono::Value::Num(x) => Value::Num(x),
    }
}

enum Body {
    Observe(Node),
    Builder,
    Function(String, Node),
    Arms(String, dispatch::Arms),
    Value(Node, Option<Annotation>),
}

#[derive(Clone)]
enum Name {
    Builder(Arc<crate::interval::list::program::Template>),
    List(lists::Operand),
    Consumer(Arc<Plan>),
    Function(usize),
    Literal(Value),
    Param,
    Slot(usize, usize),
    Later(usize),
    Capture(usize),
}

struct Scope<'a, A = Box<methods::Pending>> {
    at: Option<super::modules::At<'a>>,
    lib: &'a Prelude,
    types: &'a super::declarations::Scope,
    layouts: HashMap<usize, Arc<Layout>>,
    lifted: Vec<Option<(Function<A>, Node)>>,
    base: usize,
    methods: &'a methods::Methods,
    read_action: ReadAction<A>,
    order: Option<initialization::Order>,
    names: HashMap<String, Name>,
    locals: Vec<Vec<String>>,
    labels: Vec<(String, usize)>,
    external: Option<&'a decision::Lookup<'a>>,
}

impl<A> Scope<'_, A> {
    fn function(&mut self, param: String, rhs: &Node) -> Result<Function<A>, Diagnostic> {
        self.locals.push(vec![param]);
        let mut bindings = Vec::new();
        let body = self.result_expr(&strip(rhs)?, &mut bindings)?;
        self.locals.pop();
        Ok(Function { bindings, body })
    }

    fn resolve(&mut self, n: &Node) -> Result<Name, Diagnostic> {
        self.resolve_name(super::identifier(n)?, n)
    }

    fn resolve_name(&mut self, id: String, n: &Node) -> Result<Name, Diagnostic> {
        if self.locals.last().is_some_and(|names| names.contains(&id)) {
            return Ok(Name::Param);
        }
        if self.locals.iter().any(|names| names.contains(&id)) {
            return Err(unsupported(n));
        }
        let key = self.key(&id, n)?;
        self.lookup(&key, &id, n).map_err(|d| match self.at {
            Some(at) => at.link.locate(n, d),
            None => d,
        })
    }

    fn key<'i>(&self, id: &'i str, n: &Node) -> Result<std::borrow::Cow<'i, str>, Diagnostic> {
        if let Some(at) = self.at
            && let Some(name) = at.lookup(id, n)?
        {
            return Ok(name.into());
        }
        Ok(id.into())
    }

    fn lookup(&mut self, key: &str, id: &str, n: &Node) -> Result<Name, Diagnostic> {
        match self.names.get(key) {
            Some(x) => {
                if let Some(order) = &mut self.order {
                    order.see(x, id, n)?;
                    if !self.locals.is_empty() {
                        match x {
                            Name::Slot(_, pos) | Name::Later(pos) => return Ok(order.capture(*pos)),
                            Name::List(r) if r.span.count > 0 => {
                                return Ok(order.capture(r.required - 1));
                            }
                            _ => {}
                        }
                    }
                }
                Ok(x.clone())
            }
            None => self
                .external
                .map(|read| read(id, n))
                .transpose()?
                .flatten()
                .map(Name::from)
                .ok_or_else(|| error(n, Cause::Unknown(id.to_owned()))),
        }
    }
}
