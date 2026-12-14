//! §3.3. Pack the named record in written order (Args.Eval.order).
//! Supply positional arguments one stage at a time (Application.order).
use super::super::branch::condition::Group;
use super::{
    bindings::{Definition, Param},
    *,
};

#[derive(Clone)]
pub(super) struct Partial {
    def: Rc<Definition>,
    next: usize,
    bound_at: Option<usize>,
    pub(super) local: Env,
    protected: bool,
}

// ScriptPermission.later_argument. Unwrapping a callback changes
// visibility for its body only. The argument belongs to this call.
#[derive(Clone, Copy)]
pub(super) struct CallScope<'a> {
    pub body: &'a Env,
    pub argument: &'a Env,
}

impl<'a> CallScope<'a> {
    pub fn direct(env: &'a Env) -> Self {
        Self {
            body: env,
            argument: env,
        }
    }
}

// A C call can supply arguments past the last declared parameter.
// Only the returned arrow knows which handler will evaluate this item.
enum Actual {
    Value(Data),
    Computation(Node),
}

impl Driver<'_> {
    pub(super) fn c_call(&mut self, env: &mut Env, mut callee: Data, tail: &Node) -> Check<Data> {
        if let Data::Handler(spec, bound) = callee {
            return self.invoke_handler(env, spec, bound, &mut std::slice::from_ref(tail), tail);
        }
        if let Some(slot) = self.before_arguments(&callee, true) {
            return self.invoke_targets(slot, env, &callee, tail, effects::Invocation::C);
        }
        if tail.first_child().is_none() {
            return self.supply(env, callee, Data::unit(), tail);
        }
        let call = Arguments::read(tail)?;
        let mut args = call.items.into_iter();
        if call.named_end != 0 {
            // Later named fields must still run after preceding strict
            // arguments. Only buffer up to the last such field.
            callee = self.pack_named(env, callee, args.by_ref().take(call.named_end), tail)?;
        } else {
            // Insertion is a property of this call's first domain, even
            // when an alternative also accepts arbitrary first arguments.
            let plan = self.call_plans.get(tail).copied();
            if plan.unwrap_or_else(|| callee.optional_head()) {
                let (_, first) = args.next().ok_or_else(|| unsupported(tail))?;
                if callee.computation(1).is_some() || callee.param(1).is_none() {
                    if plan == Some(true)
                        || !self
                            .record_argument(env, &first)
                            .ok_or_else(|| unsupported(&first))?
                    {
                        callee =
                            self.supply(env, callee, Data::Record(None, Rc::default()), tail)?;
                    }
                    callee = self.single_argument(env, callee, first, tail)?;
                } else {
                    // A solved omission plan decides where the written
                    // argument goes. A strict argument still runs before
                    // any defaults of the inserted record.
                    let v = self.argument_value(env, first)?;
                    if plan == Some(true) || !matches!(v, Data::Record(None, _)) {
                        callee =
                            self.supply(env, callee, Data::Record(None, Rc::default()), tail)?;
                    }
                    callee = self.supply(env, callee, v, tail)?;
                }
            }
        }
        // A strict arrow in the public upper bound may return a handler,
        // even through an identity function or a mixed closure family.
        for (_, node) in args {
            callee = self.single_argument(env, callee, node, tail)?;
        }
        Ok(callee)
    }

    fn pack_named(
        &mut self,
        env: &mut Env,
        callee: Data,
        items: impl Iterator<Item = (Option<String>, Node)>,
        tail: &Node,
    ) -> Check<Data> {
        let mut named = Fields::new();
        let mut positional = Vec::new();
        {
            let mut probe = None;
            let mut returned = callee.definition().and_then(|(def, start)| {
                let arity = def.params.len();
                let stages = def.inferred.get()?.computation_stages().skip(arity);
                Some((arity - start, stages))
            });
            for (key, arg) in items {
                if let Some(key) = key {
                    // Args.fields is left-biased. A hidden expression still runs.
                    let value = self.argument_value(env, arg)?;
                    named.entry(key).or_insert(value);
                    continue;
                }
                let index = positional.len() + 1;
                // The returned arrow can be known only after substituting
                // the named fields, as in pick {run} = run.
                let deferred = returned.as_mut().and_then(|(declared, stages)| {
                    if index < *declared {
                        Some(false)
                    } else {
                        stages.next()
                    }
                });
                let delay = self
                    .buffered_plans
                    .get(&arg)
                    .copied()
                    .or(deferred)
                    .unwrap_or_else(|| {
                        probe
                            .get_or_insert_with(|| self.probe_buffered(env, &callee, tail))
                            .as_ref()
                            .is_some_and(|args| args.contains(&arg))
                    });
                if delay {
                    positional.push(Actual::Computation(arg));
                    continue;
                }
                let value = if let Some(ann) = callee.computation(index) {
                    self.defer_argument(env, arg, &ann)?
                } else {
                    self.argument_value(env, arg)?
                };
                positional.push(Actual::Value(value));
            }
        }
        let mut callee = self.supply(env, callee, Data::Record(None, Rc::new(named)), tail)?;
        for x in positional {
            callee = match x {
                Actual::Value(v) => self.supply(env, callee, v, tail)?,
                Actual::Computation(node) => self.single_argument(env, callee, node, tail)?,
            };
        }
        Ok(callee)
    }

    pub(super) fn single_call(&mut self, env: &mut Env, f: Data, tail: &Node) -> Check<Data> {
        self.single_argument(env, f, single(tail)?, tail)
    }

    pub(super) fn single_argument(
        &mut self,
        env: &mut Env,
        f: Data,
        node: Node,
        tail: &Node,
    ) -> Check<Data> {
        if let Data::Handler(spec, bound) = f {
            return self.handler_argument(env, spec, bound, tail, node);
        }
        if let Some(slot) = self.before_arguments(&f, false) {
            return self.invoke_targets(slot, env, &f, tail, effects::Invocation::Single(node));
        }
        let arg = if let Some(ann) = f.computation(0) {
            self.defer_argument(env, node, &ann)?
        } else {
            self.argument_value(env, node)?
        };
        self.supply(env, f, arg, tail)
    }

    pub(super) fn pipe_call(
        &mut self,
        env: &mut Env,
        f: Data,
        left: Group<'_>,
        site: &Node,
    ) -> Check<Data> {
        if let Data::Handler(spec, bound) = f {
            return self.pipe_handler(env, spec, bound, site, left);
        }
        if let Some(slot) = self.before_arguments(&f, false) {
            return self.invoke_targets(
                slot,
                env,
                &f,
                site,
                effects::Invocation::Pipe(left.save()),
            );
        }
        let arg = if let Some(ann) = f.computation(0) {
            self.defer_pipe(env, left, site, &ann)?
        } else {
            self.group(env, left, site)?.protected(env)
        };
        self.supply(env, f, arg, site)
    }

    pub(super) fn supply(
        &mut self,
        env: &Env,
        callee: Data,
        arg: Data,
        site: &Node,
    ) -> Check<Data> {
        let entered = self.effects.crossings;
        let mut result = self.supply_in(CallScope::direct(env), callee, arg, site)?;
        if self.effects.crossings != entered {
            result.release_since(entered + 1);
        }
        Ok(result)
    }

    pub(super) fn supply_in(
        &mut self,
        scope: CallScope<'_>,
        callee: Data,
        arg: Data,
        site: &Node,
    ) -> Check<Data> {
        let env = scope.body;
        let mut part = match callee {
            Data::Callback(f) => return self.callback(scope, &f, arg, site),
            Data::Resume(k) => return self.resume(env, &k, arg, None, site),
            Data::Closure(slot) => return self.call_closure(slot, scope, arg, site),
            Data::Restricted(key, f) => {
                return self.restricted_call(key, scope, Rc::unwrap_or_clone(f), arg, site);
            }
            Data::Continuation(closure, pat, stmt) => {
                let mut local = Rc::unwrap_or_clone(closure);
                self.bind(&mut local, &pat, arg, site)?;
                return self.statements(local, stmt.next_sibling());
            }
            Data::Fold(f) => return self.fold_arg(env, f, arg, site),
            Data::Keyed(xs, None) => {
                return self.index_value(Rc::unwrap_or_clone(xs), arg, site, site);
            }
            Data::Keyed(xs, Some(method)) => {
                let Data::Record(Some(owner), fields) = xs.as_ref() else {
                    return Err(mismatch(site));
                };
                // The strict key has been evaluated exactly once, even
                // when the selected dictionary ignores its value.
                let field = self
                    .attached
                    .select(owner, &identifier(&method)?, arg, &method)?;
                return Ok(fields[field].clone());
            }
            Data::Arithmetic(op, left) => {
                return self.binary(Rc::unwrap_or_clone(left), op.infix(), arg, site);
            }
            Data::Lambda(closure, lambda, index) => {
                let mut local = Rc::unwrap_or_clone(closure);
                local.visible.clone_from(&env.visible);
                if let Some(pat) = lambda.first_child().filter(|p| p.kind() == K::Pattern) {
                    self.parameter(&mut local, scope.argument, &pat, arg, site)?;
                } else {
                    let arg = self.hidden_callback(scope.argument, arg);
                    let mut names = tokens(&lambda).filter(|t| t.kind() == K::Identifier);
                    let name = names.nth(index).ok_or_else(|| unsupported(&lambda))?;
                    if name.text() != "_" {
                        local.insert(name.text().to_owned(), arg);
                    }
                    if names.next().is_some() {
                        drop(names);
                        return Ok(Data::Lambda(Rc::new(local), lambda, index + 1));
                    }
                }
                let body = lambda.last_child().ok_or_else(|| unsupported(&lambda))?;
                return self.call_body(&mut local, &body);
            }
            Data::Function(f) => Partial::new(f),
            Data::Partial(p) => Rc::unwrap_or_clone(p),
            Data::Symbol(Tag::Error(_), None) => return Err(error(site, Cause::Arity)),
            Data::Symbol(Tag::Enum(key), None) if !self.types.unary(key) => {
                return Err(error(site, Cause::Arity));
            }
            Data::Symbol(s, None) => return Ok(s.build(arg)),
            _ => return Err(mismatch(site)),
        };
        let f = &part.def;
        if let Some(entry) = f.entry
            && f.params.len() == 1
            && let Data::Scalar(_, e) | Data::Inferred(e) = &arg
        {
            return Ok(self.inferred(Expr::Call(entry, Box::new(e.clone()))));
        }
        if !part.protected {
            part.local.inherit(env);
        } else {
            part.local.visible.clone_from(&env.visible);
        }
        let param = f
            .params
            .get(part.next)
            .ok_or_else(|| error(site, Cause::Arity))?;
        match param {
            Param::Unit if !matches!(arg, Data::Tuple(ref t) if t.is_empty()) => {
                return Err(mismatch(site));
            }
            Param::Unit => (),
            Param::Pattern { .. }
                if f.scheme
                    .as_ref()
                    .is_some_and(|s| s.args[part.next].live.is_none()) =>
            {
                let s = f.scheme.as_ref().unwrap();
                let value = self.hidden_callback(scope.argument, arg);
                part.local.insert(s.args[part.next].name.clone(), value);
            }
            Param::Pattern { node, .. } => {
                self.parameter(&mut part.local, scope.argument, node, arg, site)?
            }
        }
        part.next += 1;
        if part.next < f.params.len() {
            part.bound_at.get_or_insert(self.steps.len());
            return Ok(Data::Partial(Rc::new(part)));
        }
        self.finish(f, part.local, part.bound_at, site)
    }

    pub(super) fn receiver(
        &mut self,
        env: &Env,
        f: Rc<Definition>,
        value: Data,
        site: &Node,
    ) -> Check<Data> {
        let mut part = Partial::new(f);
        let name = part
            .def
            .receiver
            .as_ref()
            .ok_or_else(|| unsupported(site))?;
        part.local.insert(name.clone(), value);
        if !part.def.params.is_empty() {
            part.bound_at = Some(self.steps.len());
            return Ok(Data::Partial(Rc::new(part)));
        }
        part.local.inherit(env);
        self.finish(&part.def, part.local, None, site)
    }

    fn finish(
        &mut self,
        f: &Definition,
        mut local: Env,
        bound_at: Option<usize>,
        site: &Node,
    ) -> Check<Data> {
        if let Some(s) = &f.scheme {
            return self.abstract_body(s, f, local, bound_at, site);
        }
        let first = self.effects.pending();
        let v = self
            .function_body(f, &mut local, bound_at, site)
            .map_err(|mut diagnostic| {
                // Imported definitions live in a different source buffer. Keep
                // their cause, but report the offending use in this source.
                if f.body.ancestors().last() != site.ancestors().last() {
                    diagnostic.range = site.text_range().into();
                }
                diagnostic
            })?;
        self.effects.locate_sends(first, &f.body, site);
        match &f.result {
            Some(t) if f.inferred.get().is_some() && rows::annotation(t).is_some() => {
                self.checked_result(v, t, site)
            }
            Some(t) => self.expect(v, t, site),
            None => Ok(v),
        }
    }

    pub(super) fn argument(
        &mut self,
        env: &mut Env,
        rest: &mut &[Node],
        site: &Node,
    ) -> Check<Data> {
        let Some((node, tail)) = rest.split_first() else {
            return Err(error(site, Cause::Arity));
        };
        *rest = tail;
        if node.kind() == K::CallTail && node.children().next().is_none() {
            return Ok(Data::unit());
        }
        if !matches!(
            node.kind(),
            K::MlArgument | K::CallTail | K::ColonApplicationTail
        ) {
            return Err(unsupported(node));
        }
        self.argument_value(env, single(node)?)
    }

    pub(super) fn argument_value(&mut self, env: &mut Env, arg: Node) -> Check<Data> {
        if let Some(block) = product::argument_record(&arg) {
            return self.record(env, &block);
        }
        Ok(self.expr(env, &arg)?.protected(env))
    }
}

pub(super) fn lambda_names(node: &Node) -> Check<Vec<String>> {
    let names = tokens(node)
        .filter(|t| t.kind() == K::Identifier)
        .map(|t| t.text().to_owned())
        .collect::<Vec<_>>();
    if names.is_empty() || tokens(node).any(|t| t.kind() == K::SigilIdentifier) {
        return Err(unsupported(node));
    }
    for (i, name) in names.iter().enumerate() {
        if name != "_" && names[..i].contains(name) {
            return Err(error(node, Cause::Duplicate(name.clone())));
        }
    }
    Ok(names)
}

impl Partial {
    // Local definitions have the same value environment as lambdas.
    // Reuse the partial closure at argument zero, capturing only lexical
    // reads. Dynamic handlers enter separately when the function is
    // called or passed across a callback boundary.
    pub(super) fn capture(def: Rc<Definition>, env: &Env, name: &str) -> Data {
        let mut part = Self::new(def);
        for token in &part.def.references {
            let key = token.text();
            if key == name
                || token
                    .parent()
                    .and_then(|n| n.next_sibling())
                    .is_some_and(|n| n.kind() == K::PathTail)
            {
                continue;
            }
            let alias = key.strip_prefix('&').map(|s| format!("${s}"));
            let key = alias.as_deref().unwrap_or(key);
            if let Some(value) = env.get(key) {
                part.local.insert(key.to_owned(), value.clone());
            }
        }
        if part.local.names.is_empty() {
            Data::Function(part.def)
        } else {
            Data::Partial(Rc::new(part))
        }
    }

    pub(super) fn target(&self) -> &Rc<Definition> {
        &self.def
    }

    pub(super) fn thunk(&self) -> Option<Node> {
        (self.def.result.is_none() && matches!(&self.def.params[self.next..], [Param::Unit]))
            .then(|| self.def.body.clone())
    }

    fn new(def: Rc<Definition>) -> Self {
        Self {
            local: Env::at(def.position),
            def,
            next: 0,
            bound_at: None,
            protected: false,
        }
    }
}

impl Data {
    // Crossing a callback boundary protects the handlers already in
    // scope. Further forwarding cannot replace them with a nearer one.
    pub(super) fn protected(self, env: &Env) -> Self {
        let mut part = match self {
            Self::Restricted(key, f) => {
                return Self::Restricted(key, Rc::new(Rc::unwrap_or_clone(f).protected(env)));
            }
            Self::Function(f) => Partial::new(f),
            Self::Partial(p) if !p.protected => Rc::unwrap_or_clone(p),
            _ => return self,
        };
        part.local.inherit(env);
        part.protected = true;
        Self::Partial(Rc::new(part))
    }

    fn definition(&self) -> Option<(&Definition, usize)> {
        match self {
            Self::Restricted(_, f) => f.definition(),
            Self::Callback(c) => c.callee.definition(),
            Self::Function(f) => Some((f, 0)),
            Self::Partial(p) => Some((&p.def, p.next)),
            _ => None,
        }
    }

    fn param(&self, index: usize) -> Option<&Param> {
        let (def, start) = self.definition()?;
        def.params.get(start + index)
    }

    pub(super) fn computation(&self, index: usize) -> Option<Node> {
        match self.param(index)? {
            Param::Pattern {
                computation: true,
                node,
                ..
            } => node.last_child(),
            _ => None,
        }
    }

    pub(super) fn needs_syntax(&self, c_style: bool) -> bool {
        if matches!(self, Self::Handler(..)) {
            return true;
        }
        if !c_style {
            return matches!(
                self.param(0),
                Some(Param::Pattern {
                    computation: true,
                    ..
                })
            );
        }
        self.optional_head()
            || self.definition().is_some_and(|(def, start)| {
                def.params[start..].iter().any(|p| {
                    matches!(
                        p,
                        Param::Pattern {
                            computation: true,
                            ..
                        }
                    )
                }) || def.inferred.get().is_some_and(|s| {
                    s.computation_stages()
                        .skip(def.params.len())
                        .any(|deferred| deferred)
                })
            })
    }

    fn optional_head(&self) -> bool {
        let Some((def, start)) = self.definition() else {
            return false;
        };
        matches!(
            def.params.get(start),
            Some(Param::Pattern {
                optional_record: true,
                ..
            })
        ) || def
            .inferred
            .get()
            .is_some_and(|scheme| scheme.optional_at(start))
    }
}

// §3.3 and ScriptRows.Defaults.positional. Classify the entire list
// once, preserving source order for both checking and execution.
pub(super) struct Arguments {
    pub named_end: usize,
    pub items: Vec<(Option<String>, Node)>,
}

impl Arguments {
    pub fn read(tail: &Node) -> Check<Self> {
        let mut named_end = 0;
        let mut items = Vec::new();
        for arg in tail.children() {
            if let Some((key, rhs)) = named_argument(&arg)? {
                named_end = items.len() + 1;
                items.push((Some(key), rhs));
            } else {
                items.push((None, arg));
            }
        }
        Ok(Self { named_end, items })
    }
}

fn named_argument(arg: &Node) -> Check<Option<(String, Node)>> {
    if let Some((id, assign)) = named_parts(arg) {
        return Ok(Some((identifier(&id)?, one(&assign, K::OperatorChain)?)));
    }
    Ok(None)
}

pub(super) fn named_parts(arg: &Node) -> Option<(Node, Node)> {
    let mut nodes = arg.children();
    if let (Some(id), Some(assign), None) = (nodes.next(), nodes.next(), nodes.next())
        && id.kind() == K::IdentifierExpression
        && assign.kind() == K::AssignmentTail
        && tokens(&id)
            .next()
            .is_some_and(|t| t.kind() == K::Identifier)
    {
        return Some((id, assign));
    }
    None
}
