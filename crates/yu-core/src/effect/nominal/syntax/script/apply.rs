//! §3.3. Pack the named record in written order (Args.Eval.order).
//! Supply positional arguments one stage at a time (Application.order).
use super::super::branch::condition::{Group, SavedGroup, Tree};
use super::{
    bindings::{Definition, Param},
    *,
};

mod dag;
mod sites;
pub(super) use dag::Calls;
pub(super) use sites::{Operands, Site, View};

// A pipe's left side can be either parsed or cached. Keep a borrow
// through synchronous calls and handlers. Only suspending it needs a copy.
pub(super) trait Pipe {
    fn evaluate(&self, d: &mut Driver<'_>, env: &mut Env, site: &Node) -> Check<Data>;
    fn operands(&self) -> Option<&[Node]>;
    fn save(&self) -> SavedGroup;
    fn view(&self) -> Group<'_>;
}

impl<N: AsRef<[Node]>, P: std::borrow::Borrow<Node>> Pipe for Tree<N, P> {
    fn evaluate(&self, d: &mut Driver<'_>, env: &mut Env, site: &Node) -> Check<Data> {
        d.group(env, self, site)
    }

    fn operands(&self) -> Option<&[Node]> {
        match self {
            Tree::Operand(nodes) => Some(nodes.as_ref()),
            _ => None,
        }
    }

    fn save(&self) -> SavedGroup {
        self.save()
    }

    fn view(&self) -> Group<'_> {
        self.view()
    }
}

// A function can cross a callback boundary before receiving any
// argument. Keep lexical evidence separate from the recursion guard.
#[derive(Default, Clone)]
pub(super) struct BoundAt {
    pub pc: Option<usize>,
    pub evidence: Option<cps::EvidenceSite>,
}

impl BoundAt {
    fn bind(&mut self, driver: &Driver<'_>, site: &Node) {
        if self.pc.is_none() {
            self.pc = Some(driver.steps.len());
            if self.evidence.is_none() {
                self.evidence = driver.cps.as_ref().map(|c| c.evidence_site(site));
            }
        }
    }
}

#[derive(Clone)]
pub(super) struct Partial {
    def: Rc<Definition>,
    type_arguments: Option<Box<HashMap<String, kinds::Term>>>,
    pub(super) next: usize,
    bound_at: BoundAt,
    pub(super) local: Env,
    protected: bool,
    group: Option<Rc<Fields>>,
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
    pub(super) fn c_call(&mut self, env: &mut Env, callee: Data, tail: &Node) -> Check<Data> {
        self.c_call_at(env, callee, Site::fresh(tail))
    }

    pub(super) fn c_call_at(
        &mut self,
        env: &mut Env,
        mut callee: Data,
        site: Site<'_>,
    ) -> Check<Data> {
        let tail = site.tail;
        if let Data::Handler(spec, bound) = callee {
            return self.invoke_handler(env, spec, bound, &mut std::slice::from_ref(tail), tail);
        }
        if let Some(slot) = self.before_arguments(&callee, true) {
            return self.invoke_targets(slot, env, &callee, tail, effects::Invocation::C);
        }
        let call = site.arguments()?;
        #[cfg(all(feature = "pdf", not(target_arch = "wasm32")))]
        if self.lib.render_site.is_some() {
            self.record_panel_call(env, &callee, tail, &call);
        }
        let mut args = call.items.iter().cloned();
        if call.named_end != 0 {
            // Later named fields must still run after preceding strict
            // arguments. Only buffer up to the last such field.
            callee = self.pack_named(env, callee, args.by_ref().take(call.named_end), tail)?;
        } else {
            // Insertion is a property of this call's first domain, even
            // when an alternative also accepts arbitrary first arguments.
            let plan = self.decisions.call_plans.get(tail).copied();
            let optional = plan.unwrap_or_else(|| callee.optional_head());
            if plan.is_none()
                && (!optional || args.len() == 0)
                && let Some(capture) = &mut self.cps
            {
                capture.first_actual(tail, optional, Some(false));
            }
            if args.len() == 0 {
                // Unit is a known non-record first argument.
                if optional {
                    callee = self.supply(env, callee, Data::Record(None, Rc::default()), tail)?;
                    if matches!(callee, Data::Never(_)) {
                        return Ok(callee);
                    }
                }
                return self.supply(env, callee, Data::unit(), tail);
            }
            if optional {
                let (_, first) = args.next().ok_or_else(|| unsupported(tail))?;
                let deferred = match callee.param(1) {
                    Some(next) => next.computation.is_some(),
                    None => !callee.definition().is_some_and(|(def, start)| {
                        def.inferred
                            .get()
                            .is_some_and(|s| s.non_callable_result(start + 1))
                    }),
                };
                let record = if plan == Some(true) {
                    Some(false)
                } else {
                    self.record_argument(env, &first)
                };
                if plan.is_none()
                    && let Some(capture) = &mut self.cps
                {
                    capture.first_actual(tail, true, record);
                }
                let omit = record == Some(false);
                if omit {
                    // The solved insertion is an application, not just an
                    // argument shift. Bind defaults before the written argument.
                    callee = self.supply(env, callee, Data::Record(None, Rc::default()), tail)?;
                    if matches!(callee, Data::Never(_)) {
                        return Ok(callee);
                    }
                }
                if deferred {
                    if !omit {
                        // Do not evaluate a possible computation to find its shape.
                        record.ok_or_else(|| unsupported(&first))?;
                    }
                    callee = self.single_argument(env, callee, first, tail)?;
                } else {
                    let v = self.argument_value(env, first)?;
                    if !omit && !matches!(v, Data::Record(None, _)) {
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
                    .decisions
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
        let arg = if matches!(f, Data::Symbol(Tag::Err, None)) {
            self.error_constructor(env, &node, None)
                .map(|v| v.protected(env))
        } else if let Some(ann) = f.computation(0) {
            self.defer_argument(env, node, &ann)
        } else {
            self.argument_value(env, node)
        }?;
        self.supply(env, f, arg, tail)
    }

    pub(super) fn pipe_call(
        &mut self,
        env: &mut Env,
        f: Data,
        left: &dyn Pipe,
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
            self.defer_pipe(env, left.save(), site, &ann)?
        } else {
            let value = left.evaluate(self, env, site)?;
            let operand = match left.operands() {
                Some([n]) => Some(n),
                _ => None,
            };
            self.protect_argument(env, value, operand)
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
            result.release_while(&mut self.effects, &|at| at > entered);
        }
        Ok(result)
    }

    fn run_reference(
        &mut self,
        scope: CallScope<'_>,
        reference: &Data,
        arg: Data,
        site: &Node,
    ) -> Check<Data> {
        if let Data::Cell(place) = reference {
            let old = self.read_cell(place, site)?;
            let next = self.supply_in(scope, arg, old, site)?;
            if matches!(next, Data::Never(_)) {
                return Ok(next);
            }
            self.update(place, None, next, site)?;
            return Ok(Data::unit());
        }
        let run = reference.reference_run().ok_or_else(|| mismatch(site))?;
        let result = self.supply_in(scope, run, arg, site)?;
        references::unit(result, site)
    }

    pub(super) fn supply_in(
        &mut self,
        scope: CallScope<'_>,
        callee: Data,
        arg: Data,
        site: &Node,
    ) -> Check<Data> {
        let env = scope.body;
        // Recursive calls keep this dispatcher live for every argument.
        // Temporary storage for constructors and reference operations
        // belongs only to the calls that actually need it.
        match callee {
            Data::Function(f) => self.supply_parameter(scope, Partial::new(f), arg, site),
            Data::OpenMember(prefix) => self.extend_member(scope, prefix, arg, site),
            Data::Partial(p) => self.supply_parameter(scope, Rc::unwrap_or_clone(p), arg, site),
            Data::Callback(f) => self.callback(scope, &f, arg, site),
            Data::Fold(f) => self.fold_arg(env, f, arg, site),
            Data::Lambda(closure, lambda, index) => {
                self.supply_lambda(scope, closure, lambda, index, arg, site)
            }
            other => self.supply_action(scope, other, arg, site),
        }
    }

    // Only a lambda needs an owned lexical environment and a parameter
    // cursor. Named functions and callbacks can recurse without them.
    fn supply_lambda(
        &mut self,
        scope: CallScope<'_>,
        closure: Rc<Env>,
        lambda: Node,
        index: usize,
        arg: Data,
        site: &Node,
    ) -> Check<Data> {
        let env = scope.body;
        let mut local = Rc::unwrap_or_clone(closure);
        if local.role_slots.is_some() {
            self.decisions.activate_lambda(&lambda, &mut local);
        }
        local.visible.enter(&env.visible);
        let entered = self.effects.crossings;
        let release = local.visible.returning_to(&env.visible, entered);
        let mut params = lambda::parameters(&lambda);
        match params.nth(index).ok_or_else(|| unsupported(&lambda))? {
            lambda::Parameter::Name(t) => {
                let arg = self.hidden_callback(scope.argument, arg);
                if t.text() != "_" {
                    local.insert(t.text().to_owned(), arg);
                }
            }
            lambda::Parameter::Pattern(pat) => match Param::read(pat) {
                Param::Unit => check_unit(&arg, site)?,
                Param::Pattern { node, .. } => {
                    self.parameter(&mut local, scope.argument, &node, arg, site)?;
                }
            },
        }
        local
            .visible
            .enter_parameters(entered, self.effects.crossings);
        if params.next().is_some() {
            return Ok(Data::Lambda(Rc::new(local), lambda, index + 1));
        }
        let body = lambda.last_child().ok_or_else(|| unsupported(&lambda))?;
        self.activate_numbers(&body, &mut local);
        // A lambda may come from another file (including a lazy operator).
        // Unhandled operations are diagnosed after this call has returned.
        let first = self.effects.pending();
        let value = self.with_call(&body, |d| {
            if lambda.kind() == K::ForStatement
                && let Some(binder) = lambda.first_child().filter(|n| n.kind() == K::ForLabel)
            {
                d.labelled_step(local, &binder, &body)
            } else {
                d.scoped_expr(local, &body)
            }
        })?;
        self.effects.locate_sends(first, &body, site);
        Ok(release(value, &mut self.effects))
    }

    fn supply_action(
        &mut self,
        scope: CallScope<'_>,
        callee: Data,
        arg: Data,
        site: &Node,
    ) -> Check<Data> {
        let env = scope.body;
        match callee {
            Data::Parser(rule) => {
                check_unit(&arg, site)?;
                self.parse_static(env, rule, site)
            }
            Data::RuleAction(sequence) => {
                check_unit(&arg, site)?;
                self.parse_sequence(env, &sequence, site)
            }
            Data::ReferenceGet(reference) => {
                check_unit(&arg, site)?;
                self.read_reference(env, &reference, site)
            }
            Data::ReferenceRun(reference) => self.run_reference(scope, &reference, arg, site),
            Data::SelectedRun(choice) => {
                self.supply_in(scope, Rc::unwrap_or_clone(choice).callee, arg, site)
            }
            Data::CheckedRun(center, run) => {
                let callback = Data::CheckedUpdate(center, Rc::new(arg));
                self.supply_in(scope, Rc::unwrap_or_clone(run), callback, site)
            }
            Data::CheckedUpdate(center, callback) => {
                let value = self.reference_center_value(arg, &center, site)?;
                let next = self.supply_in(scope, Rc::unwrap_or_clone(callback), value, site)?;
                self.reference_center_value(next, &center, site)
            }
            Data::ReadFirst(id) => {
                if self.labels[id].closed {
                    return Err(error(site, Cause::UnhandledReference));
                }
                self.leave(Some(id), arg, site)
            }
            Data::Patch(patch) => {
                let patch = Rc::unwrap_or_clone(patch);
                self.apply_patch(arg, &patch.path, patch.change, patch.view, site)
            }
            Data::Operation(id, ..) => self.perform(env, id, arg, site),
            Data::Resume(k) => self.resume(env, &k, arg, None, site),
            Data::Closure(slot) => self.call_closure(slot, scope, arg, site),
            Data::ReturnedArgs(slot, args) => {
                self.supply_returned(slot, scope, Rc::unwrap_or_clone(args), arg, site)
            }
            Data::Restricted(key, f) => {
                self.restricted_call(key, scope, Rc::unwrap_or_clone(f), arg, site)
            }
            Data::Continuation(closure, pat, stmt) => {
                let mut local = Rc::unwrap_or_clone(closure);
                // §3c.7. The binding is the continuation's parameter.
                self.bind_argument(&mut local, &pat, arg, site)?;
                self.statements(local, stmt.next_sibling())
            }
            Data::Keyed(xs, input) => {
                let value = Rc::unwrap_or_clone(xs);
                match input {
                    attached::PendingInput::Index => self.index_value(env, value, arg, site, site),
                    attached::PendingInput::Key(method, base) => {
                        let mut arg = arg;
                        arg.recover_representation(|| base);
                        self.call_dictionary(env, value, &identifier(&method)?, arg, &method, site)
                    }
                    attached::PendingInput::Pair(method, None) => Ok(Data::Keyed(
                        Rc::new(value),
                        attached::PendingInput::Pair(method, Some(Rc::new(arg))),
                    )),
                    attached::PendingInput::Pair(method, Some(left)) => self.call_unary(
                        scope,
                        value,
                        &identifier(&method)?,
                        attached::UnaryArgs::Pair(Rc::unwrap_or_clone(left), arg),
                        &method,
                        site,
                    ),
                    attached::PendingInput::Argument(method) => self.call_unary(
                        scope,
                        value,
                        &identifier(&method)?,
                        attached::UnaryArgs::One(arg),
                        &method,
                        site,
                    ),
                }
            }
            Data::Numeric(f) => self.numeric(f, arg, site),
            Data::Arithmetic(op, left, evidence) => {
                let arg = self.operand(&left, arg, &evidence.origin, site)?;
                self.source_binary(
                    (Rc::unwrap_or_clone(left), arg),
                    op.infix(),
                    site,
                    evidence.selected,
                    (
                        &evidence.origin,
                        evidence.origin.text_range().start().into(),
                    ),
                )
            }
            Data::Thunk(closure, group, origin) => {
                check_unit(&arg, site)?;
                let mut local = Rc::unwrap_or_clone(closure);
                local.visible.enter(&env.visible);
                let release = local
                    .visible
                    .returning_to(&env.visible, self.effects.crossings);
                self.group(&mut local, group.as_ref(), &origin)
                    .map(|v| release(v, &mut self.effects))
            }
            Data::Symbol(Tag::Enum(key), None) if self.types.view_branch(key) => Ok(
                Data::Constructor(key, Rc::new(vec![self.view_input(arg, site)?])),
            ),
            Data::Constructor(key, left) if self.types.view_branch(key) => {
                let right = self.view_input(arg, site)?;
                let pair = Data::Tuple([left[0].clone(), right].into());
                Ok(Tag::Enum(key).build(pair))
            }
            Data::Constructor(key, prior) => self.constructor_argument(key, prior, arg, site),
            Data::Symbol(Tag::Error(_), None) => Err(error(site, Cause::Arity)),
            Data::Symbol(Tag::Enum(key), None) if !self.types.unary(key) => {
                Err(error(site, Cause::Arity))
            }
            Data::Symbol(tag @ Tag::Enum(key), None)
                if self.attached.variants.contains_key(&tag) =>
            {
                self.constructor_argument(key, Rc::default(), arg, site)
            }
            Data::Symbol(tag @ Tag::Enum(key), None)
                if let Some(fields) = self.types.fixed_types(key) =>
            {
                let arg = if let [ty] = fields.as_slice() {
                    self.expect(arg, ty, site)?
                } else {
                    let Data::Tuple(parts) = arg else {
                        return Err(mismatch(site));
                    };
                    if parts.len() != fields.len() {
                        return Err(mismatch(site));
                    }
                    let items = parts
                        .iter()
                        .zip(fields)
                        .map(|(part, ty)| self.expect(part.clone(), &ty, site))
                        .collect::<Check<Vec<_>>>()?;
                    Data::Tuple(items.into())
                };
                if self.lib.standard_entry && self.lib.exports.owner("range") == Some(key.owner) {
                    return self.range_from_bounds(arg, site);
                }
                Ok(tag.build(arg))
            }
            Data::Symbol(s, None) => Ok(s.build(arg)),
            callee => Err(callee.incompatible(site, "function")),
        }
    }

    fn supply_parameter(
        &mut self,
        scope: CallScope<'_>,
        mut part: Partial,
        arg: Data,
        site: &Node,
    ) -> Check<Data> {
        let env = scope.body;
        if let Some(group) = part.group.take() {
            part.local.peers = Some(Rc::new(Partial::peers(group, &part.local)));
        }
        // GroupedDispatch.Route.capture_at. A higher-order argument can
        // already carry the choice made at its original lookup site.
        if part.next == 0 && part.local.role_slots.is_none() {
            // This call chooses dictionaries independently of the payload
            // held in the argument. Retain the choice across partial calls.
            part.local.role_slots = self.role_choices(env, site);
        }
        let f = &part.def;
        if let Some(entry) = f.entry
            && f.params.len() == 1
            // The closed entry shares one representation across calls.
            // Keep it for the default integer dictionary. Wider instances
            // need their own argument slots, including on recursive edges.
            && part.local.numeric.is_none()
            && part.local.role_slots.is_none()
            && !(matches!(arg.upper_tag(), Some(Base::Rat | Base::Float))
                && f.inferred.get().is_some_and(|s| s.has_arithmetic_inputs()))
            && let Data::Scalar(_, e) | Data::Inferred(e, _) = &arg
        {
            if let Some(c) = &mut self.cps {
                c.scalar(site);
            }
            let address = self.library.activate(entry)?;
            return Ok(self.inferred(Expr::Call(address, Box::new(e.clone()))));
        }
        if !part.protected {
            part.local.inherit(env);
        } else {
            part.local.visible.enter(&env.visible);
        }
        let entered = self.effects.crossings;
        let release = part.local.visible.returning_to(&env.visible, entered);
        let arg = self.adapt_callback(arg, site);
        self.bind_supplied(scope, &mut part, arg, site)?;
        let f = &part.def;
        part.local
            .visible
            .enter_parameters(entered, self.effects.crossings);
        part.next += 1;
        if part.next < f.params.len() {
            part.bound_at.bind(self, site);
            return Ok(Data::Partial(Rc::new(part)));
        }
        self.finish(f, part.local, part.bound_at, site)
            .map(|v| release(v, &mut self.effects))
    }

    // Parameter matching may itself drive inference. Let its working
    // storage go before compiling the next function body.
    fn bind_supplied(
        &mut self,
        scope: CallScope<'_>,
        part: &mut Partial,
        arg: Data,
        site: &Node,
    ) -> Check<()> {
        let f = &part.def;
        let param = f
            .params
            .get(part.next)
            .ok_or_else(|| error(site, Cause::Arity))?;
        if self.attached.kinds.active
            && let Param::Pattern {
                node, effective, ..
            } = param
            && let Some(ty) = effective.open(node).and_then(|p| p.annotation)
            && self.attached.kinds.constructor_header(self, &ty)
        {
            self.check_application(&arg, &ty, site, part.type_arguments.get_or_insert_default())?;
        }
        match param {
            Param::Unit => check_unit(&arg, site)?,
            Param::Pattern { .. }
                if f.erased()
                    .is_some_and(|s| s.args[part.next].live().is_none()) =>
            {
                let s = f.erased().unwrap();
                let value = self.hidden_callback(scope.argument, arg);
                part.local.insert(s.args[part.next].name.clone(), value);
            }
            Param::Pattern {
                node, effective, ..
            } => {
                let arg = if !self.casts.is_empty()
                    && effective.open(node).is_none_or(|p| p.annotation.is_none())
                    && let Some(expected) = f
                        .inferred
                        .get()
                        .and_then(|scheme| scheme.expected_input(part.next))
                {
                    self.enter_inferred(arg, &expected, false, site)?
                } else {
                    arg
                };
                if f.inferred.get().is_some()
                    && f.receiver.is_none()
                    && f.clauses.is_empty()
                    && let Ok(shape) = bindings::BindingShape::read(node)
                    && shape.head.kind() == K::IdentifierPattern
                    && references::key(&shape.head).is_none()
                    && shape.annotation.as_ref().is_some_and(|ty| {
                        rows::annotation(ty).is_none()
                            && self.checked_enum_header_type(ty).is_some()
                    })
                {
                    let arg = self.hidden_callback(scope.argument, arg);
                    self.bind_checked_enum_argument(&mut part.local, node, arg, site)?;
                } else {
                    self.parameter(&mut part.local, scope.argument, node, arg, site)?;
                }
            }
        }
        Ok(())
    }

    pub(super) fn receiver(
        &mut self,
        env: &Env,
        f: Rc<Definition>,
        value: Data,
        site: &Node,
    ) -> Check<Data> {
        self.require_method(&f)?;
        let mut part = Partial::new(f);
        let receiver = part
            .def
            .receiver
            .as_ref()
            .ok_or_else(|| unsupported(site))?;
        for premise in receiver.inherited.iter() {
            self.attached.check_fixed_receiver(premise, &value, site)?;
        }
        part.local.insert(receiver.name.clone(), value);
        if !part.def.params.is_empty() {
            part.bound_at.bind(self, site);
            return Ok(Data::Partial(Rc::new(part)));
        }
        part.local.inherit(env);
        self.finish(&part.def, part.local, part.bound_at, site)
    }

    fn finish(
        &mut self,
        f: &Rc<Definition>,
        local: Env,
        bound_at: BoundAt,
        site: &Node,
    ) -> Check<Data> {
        if self.calls.is_some() {
            return self.check_call(f, local, bound_at, site);
        }
        self.expand_call(f, local, bound_at, site)
    }

    fn expand_call(
        &mut self,
        f: &Definition,
        mut local: Env,
        bound_at: BoundAt,
        site: &Node,
    ) -> Check<Data> {
        if let Some(s) = f.erased() {
            return self.abstract_body(s, f, local, bound_at, site);
        }
        let pending = match self.scalar_call(f, &mut local) {
            scalar_calls::Action::Reuse(result) => return Ok(result),
            scalar_calls::Action::Compile(pending) => pending,
        };
        self.function_numbers(f, &mut local);
        if let Some(s) = f.inferred.get().or_else(|| f.lifted.get()) {
            s.specialize_dispatch(f, &mut local);
        }
        let first = self.effects.pending();
        let v = if let Some(scheme) = f.inferred.get().filter(|s| !s.error_lifts.is_empty()) {
            if let Some(capture) = &mut self.cps {
                capture.lifts(
                    &f.body,
                    self.effects.catalog.error_names(&scheme.error_lifts),
                );
            }
            let handler = effects::ErrorHandler {
                wrap: None,
                direct: &[],
                imports: &scheme.error_lifts,
            };
            self.install(
                &local,
                local.clone(),
                handler.template(),
                site,
                |driver, inside| driver.function_body(f, std::mem::take(inside), bound_at, site),
            )
        } else {
            self.function_body(f, local, bound_at, site)
        }
        .map_err(|mut diagnostic| {
            // Only an error relative to the imported body moves to the call.
            // A callback may already have located it in a user document.
            // An implementation keeps the place of its own body.
            if diagnostic.source.is_none()
                && !matches!(diagnostic.cause, Cause::UndeclaredEffect(_))
                && f.body.ancestors().last() != site.ancestors().last()
            {
                diagnostic.range = site.text_range().into();
            }
            diagnostic
        })?;
        self.effects.locate_sends(first, &f.body, site);
        let result = self.check_return(f, site, first, v)?;
        Ok(match pending {
            Some(start) => start.finish(self, f, result),
            None => result,
        })
    }

    fn check_return(&mut self, f: &Definition, site: &Node, first: usize, v: Data) -> Check<Data> {
        match &f.result {
            Some(t)
                if f.inferred.get().is_some()
                    && f.receiver.is_none()
                    && f.clauses.is_empty()
                    && self.checked_enum_header_type(t).is_some() =>
            {
                self.writes(t, site, &f.body, |d| d.checked_enum_header(v, t, site))
            }
            Some(t) if f.inferred.get().is_some() && product::value_variable(t).is_some() => Ok(v),
            Some(t) if f.inferred.get().is_some() && rows::annotation(t).is_some() => {
                self.writes(t, site, &f.body, |d| d.checked_result(v, t, site, true))
            }
            Some(t)
                if f.receiver.is_some()
                    && rows::annotation(t).is_some_and(|row| row.first_child().is_none()) =>
            {
                if self.effects.pending() > first {
                    return Err(mismatch(t));
                }
                self.writes(t, site, &f.body, |d| d.checked_result(v, t, site, false))
            }
            Some(t) => self.writes(t, site, &f.body, |d| {
                d.expect_in(v, t, site, f.inferred.get().is_some())
            }),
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
        if node.kind() == K::CallTail && argument_shape(node, []) {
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
        let value = self.expr(env, &arg)?;
        Ok(self.protect_argument(env, value, Some(&arg)))
    }

    fn protect_argument(&self, env: &Env, value: Data, source: Option<&Node>) -> Data {
        let mut value = value.protected(env);
        if let Some(capture) = &self.cps
            && let Data::Partial(part) = &mut value
            && part.next == 0
            && part.def.module_binding
            && part.bound_at.evidence.is_none()
            && let Some(source) = source
            && let Some(part) = Rc::get_mut(part)
        {
            part.bound_at.evidence = capture.callback(env, source);
        }
        value
    }
}

fn check_unit(arg: &Data, site: &Node) -> Check<()> {
    if matches!(arg, Data::Tuple(t) if t.is_empty()) {
        Ok(())
    } else {
        Err(mismatch(site))
    }
}

impl Partial {
    pub(super) fn local_thunk(&self) -> Option<(&Node, &Env)> {
        self.local_callback()
            .filter(|_| matches!(self.def.params.as_slice(), [Param::Unit]))
    }

    pub(super) fn local_callback(&self) -> Option<(&Node, &Env)> {
        (self.next == 0
            && self.bound_at.pc.is_none()
            && self.group.is_none()
            && self.def.receiver.is_none()
            && self.def.clauses.is_empty()
            && ordinary_parameter(&self.def.params))
        .then_some((&self.def.body, &self.local))
    }

    pub(super) fn unannotated_local_thunk(&self) -> Option<(&Node, &Env)> {
        self.def
            .result
            .is_none()
            .then(|| self.local_thunk())
            .flatten()
    }

    // Local definitions have the same value environment as lambdas.
    // Reuse the partial closure at argument zero, capturing only lexical
    // reads. Dynamic handlers enter separately when the function is
    // called or passed across a callback boundary.
    pub(super) fn capture(value: &Data, env: &Env, name: &str) -> Data {
        let mut captured = Env::default();
        if let Some(def) = value.row_definition() {
            for key in def.lexical_names().filter(|&key| key != name) {
                Self::capture_name(&mut captured, env, key);
            }
        }
        if captured.names.is_empty() {
            value.clone()
        } else {
            Self::close(value, &captured, None)
        }
    }

    fn close(value: &Data, captured: &Env, group: Option<Rc<Fields>>) -> Data {
        match value {
            Data::Function(f) => {
                let mut part = Self::new(f.clone());
                part.local.names.clone_from(&captured.names);
                // Recursive peers share the component's incoming slots.
                // They are created before activating any member's body.
                part.local.numeric.clone_from(&captured.numeric);
                part.local.visible.capture_scopes(captured);
                part.group = group;
                Data::Partial(Rc::new(part))
            }
            Data::Handler(spec, None) => {
                let bound = effects::Bound::capture(captured, group);
                Data::Handler(spec.clone(), Some(Rc::new(bound)))
            }
            _ => unreachable!("only declarations can belong to a local component"),
        }
    }

    fn capture_name(captured: &mut Env, env: &Env, key: &str) {
        let alias = key.strip_prefix('&').map(|s| format!("${s}"));
        let key = alias.as_deref().unwrap_or(key);
        if let Some(value) = env.get(key) {
            captured.visible.capture_scopes(env);
            captured.insert(key.to_owned(), value.clone());
        }
    }

    // Store the definitions, never a closure pointing to itself.
    // Recreate the peer names on entry, outside the VM argument slots.
    pub(super) fn install_recursive(env: &mut Env, members: Fields) {
        let mut captured = Env::default();
        for f in members.values().filter_map(Data::row_definition) {
            for key in f.lexical_names().filter(|&key| !members.contains_key(key)) {
                Self::capture_name(&mut captured, env, key);
            }
        }
        env.names.extend(Self::peers(Rc::new(members), &captured));
    }

    pub(super) fn peers(group: Rc<Fields>, captured: &Env) -> Fields {
        group
            .iter()
            .map(|(name, value)| {
                (
                    name.clone(),
                    Self::close(value, captured, Some(group.clone())),
                )
            })
            .collect()
    }

    pub(super) fn target(&self) -> &Rc<Definition> {
        &self.def
    }

    pub(super) fn thunk(&self) -> Option<Node> {
        (self.def.result.is_none() && matches!(&self.def.params[self.next..], [Param::Unit]))
            .then(|| self.def.body.clone())
    }

    pub(super) fn new(def: Rc<Definition>) -> Self {
        Self {
            type_arguments: None,
            local: Env::at(def.position),
            def,
            next: 0,
            bound_at: BoundAt::default(),
            protected: false,
            group: None,
        }
    }
}

impl Env {
    pub(super) fn local_at(&self, d: &Driver<'_>, name: &str, site: &Node) -> Option<Data> {
        Some(self.selected_local(d, self.get(name)?, site))
    }

    pub(super) fn selected_local(&self, d: &Driver<'_>, local: &Data, site: &Node) -> Data {
        // OperandDemand.inert. Neither attach_results nor attach_selection
        // can reach a callee through these values. In particular, do not
        // deprive a protected callback or a restricted function of a choice.
        if matches!(
            local,
            Data::Scalar(..)
                | Data::Inferred(..)
                | Data::Tuple(_)
                | Data::Record(..)
                | Data::Sequence(_)
                | Data::List(_)
        ) {
            return local.clone();
        }
        let mut value = local.clone();
        if let Some(choices) = d.result_choices(self, site) {
            value.attach_results(choices);
        }
        let roles = d.role_choices(self, site);
        let arithmetic = self
            .numeric
            .as_ref()
            .and_then(|m| m.calls.get(&u32::from(site.text_range().start())));
        if arithmetic.is_some() || roles.is_some() {
            value.attach_selection(arithmetic.cloned(), None, roles);
        }
        value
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

    // A general alias can be wrapped in the value restriction and in
    // protection windows. Attach the evidence to a private copy of its
    // closure. Neither wrapper can be dropped or evaluated here.
    pub(super) fn attach_selection(
        &mut self,
        arithmetic: Option<Rc<rows::arithmetic::Selection>>,
        delivered: Option<rows::Received>,
        roles: Option<Rc<HashMap<usize, Base>>>,
    ) {
        let part = match self.owned_callee() {
            Self::Partial(p) => Rc::make_mut(p),
            Self::Keyed(_, attached::PendingInput::Key(_, key)) => {
                if let Some(base) = roles.as_ref().and_then(|slots| slots.get(&0)) {
                    *key = Some(*base);
                }
                return;
            }
            Self::Lambda(env, ..) => {
                let local = Rc::make_mut(env);
                if roles.is_some() {
                    local.role_slots = roles;
                }
                if arithmetic.is_some() {
                    local.numeric = arithmetic;
                }
                return;
            }
            _ => return,
        };
        if roles.is_some() {
            part.local.role_slots = roles;
        }
        if let Some(selection) = arithmetic {
            part.local.numeric = Some(selection);
        }
        if let Some(args) = delivered {
            Rc::make_mut(part.local.numeric.get_or_insert_with(Default::default)).received =
                Some(args);
        }
    }

    pub(super) fn owned_callee(&mut self) -> &mut Self {
        let mut at = self;
        loop {
            match at {
                Self::Restricted(_, v) => at = Rc::make_mut(v),
                Self::Callback(c) => at = &mut Rc::make_mut(c).callee,
                Self::Function(f) => *at = Self::Partial(Rc::new(Partial::new(f.clone()))),
                _ => return at,
            }
        }
    }

    pub(super) fn definition(&self) -> Option<(&Definition, usize)> {
        match self {
            Self::Restricted(_, f) => f.definition(),
            Self::Callback(c) => c.callee.definition(),
            Self::Function(f) => Some((f, 0)),
            Self::Partial(p) => Some((&p.def, p.next)),
            _ => None,
        }
    }

    fn lambda_params(&self) -> Option<impl Iterator<Item = lambda::Parameter> + use<>> {
        let mut value = self;
        loop {
            match value {
                Self::Restricted(_, f) => value = f,
                Self::Callback(c) => value = &c.callee,
                Self::Lambda(_, n, start) => return Some(lambda::parameters(n).skip(*start)),
                _ => return None,
            }
        }
    }

    fn param(&self, index: usize) -> Option<Domain> {
        if let Some((def, start)) = self.definition() {
            return def.params.get(start + index).map(Domain::read);
        }
        Some(Domain::lambda(self.lambda_params()?.nth(index)?))
    }

    /// A single ordinary strict argument left to supply.
    pub(super) fn concrete_unary_value(&self) -> bool {
        matches!(
            self,
            Self::Function(_) | Self::Partial(_) | Self::Lambda(..)
        ) && self.param(0).is_some()
            && self.param(1).is_none()
            && !self.needs_syntax(true)
    }

    /// Only a fully unapplied concrete thunk with an actual unit parameter.
    pub(super) fn concrete_unit_thunk(&self) -> bool {
        match self {
            Self::Function(f) => matches!(f.params.as_slice(), [Param::Unit]),
            Self::Partial(p) => p.local_thunk().is_some(),
            Self::Lambda(_, n, 0) => effects::unit_lambda(n),
            _ => false,
        }
    }

    pub(super) fn computation(&self, index: usize) -> Option<Node> {
        self.param(index)?.computation
    }

    pub(super) fn needs_syntax(&self, c_style: bool) -> bool {
        if matches!(self, Self::Handler(..)) {
            return true;
        }
        if !c_style {
            return self.computation(0).is_some();
        }
        if self.optional_head() {
            return true;
        }
        if let Some((def, start)) = self.definition() {
            return def.params[start..]
                .iter()
                .any(|p| Domain::read(p).computation.is_some())
                || def.inferred.get().is_some_and(|s| {
                    s.computation_stages()
                        .skip(def.params.len())
                        .any(|deferred| deferred)
                });
        }
        self.lambda_params()
            .is_some_and(|mut ps| ps.any(|p| Domain::lambda(p).computation.is_some()))
    }

    pub(super) fn optional_head(&self) -> bool {
        self.param(0).is_some_and(|p| p.optional_record)
            || self.definition().is_some_and(|(def, start)| {
                def.inferred
                    .get()
                    .is_some_and(|scheme| scheme.optional_at(start))
            })
    }
}

pub(super) fn ordinary_parameter(params: &[Param]) -> bool {
    matches!(params, [p] if Domain::read(p).ordinary())
}

pub(super) fn ordinary_lambda(node: &Node) -> bool {
    let mut params = lambda::parameters(node);
    params.next().is_some_and(|p| Domain::lambda(p).ordinary()) && params.next().is_none()
}

// Only these two properties of the next domain affect evaluation
// before supply. A bare lambda name is an ordinary strict parameter.
#[derive(Default)]
struct Domain {
    optional_record: bool,
    computation: Option<Node>,
}

impl Domain {
    fn ordinary(&self) -> bool {
        !self.optional_record && self.computation.is_none()
    }

    fn read(param: &Param) -> Self {
        match param {
            Param::Unit => Self::default(),
            Param::Pattern {
                node,
                optional_record,
                computation,
                ..
            } => Self {
                optional_record: *optional_record,
                computation: if *computation {
                    node.last_child()
                } else {
                    None
                },
            },
        }
    }

    fn lambda(param: lambda::Parameter) -> Self {
        match param {
            lambda::Parameter::Name(_) => Self::default(),
            lambda::Parameter::Pattern(pat) => Self::read(&Param::read(pat)),
        }
    }
}

// §3.3 and ScriptRows.Defaults.positional. Classify the entire list
// once, preserving source order for both checking and execution.
#[derive(Clone)]
pub(super) struct Arguments {
    pub named_end: usize,
    // The same argument reader serves inference and emission. Keep
    // ordinary unary and binary tails inline in both phases.
    pub items: smallvec::SmallVec<[(Option<String>, Node); 2]>,
}

impl Arguments {
    pub fn read(tail: &Node) -> Check<Self> {
        let mut named_end = 0;
        let mut items = smallvec::SmallVec::new();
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

// Most arguments are positional. Inspect the green children without
// allocating cursors or constructing diagnostics for failed probes.
// Like Node::children, ignore all tokens, including punctuation.
pub(super) use super::super::has_children as argument_shape;

pub(super) fn named_parts(arg: &Node) -> Option<(Node, Node)> {
    // A label like last= is a field name, even when the prelude also
    // defines that word as a nullary operator. Leave bare uses alone.
    let green = arg.green();
    let mut kinds = green
        .children()
        .filter_map(|e| e.into_node())
        .map(|n| n.kind());
    let head = kinds.next()?;
    if (head != K::IdentifierExpression.into() && head != K::NullfixOperatorUse.into())
        || kinds.next()? != K::AssignmentTail.into()
        || kinds.next().is_some()
    {
        return None;
    }
    let id = arg.first_child()?;
    let label = tokens(&id).next()?;
    if label.kind() != K::Identifier
        && !(id.kind() == K::NullfixOperatorUse
            && label.kind() == K::Operator
            && yu_syntax::is_yumark_identifier(label.text()))
    {
        return None;
    }
    let assign = id.next_sibling()?;
    if assign.first_token()?.text() != "=" {
        return None;
    }
    Some((id, assign))
}

// §4.7. A bare member or a proper prefix is a value. It carries evaluated
// arguments and the original protection window until a specific use of
// its scheme determines the implementation. The final stage cannot run
// without a dictionary.
#[derive(Clone)]
pub(super) struct OpenMember {
    pub site: u32,
    pub arity: usize,
    pub supplied: Vec<Data>,
    pub local: Env,
    bound_at: BoundAt,
}

impl OpenMember {
    pub(super) fn value(site: &Node, arity: usize) -> Data {
        Data::OpenMember(Rc::new(Self {
            site: u32::from(site.text_range().start()),
            arity,
            supplied: Vec::new(),
            local: Env::default(),
            bound_at: BoundAt::default(),
        }))
    }

    pub(super) fn bind(&self, f: &Data) -> Option<Data> {
        if self.supplied.is_empty() {
            return Some(f.clone());
        }
        let Data::Function(def) = f else {
            return None;
        };
        let mut p = Partial::new(def.clone());
        p.bound_at = self.bound_at.clone();
        p.local = self.local.clone();
        p.local.position = def.position;
        // All stage names were verified by check_result_member. No
        // default expression, argument or pattern is evaluated here.
        for (arg, param) in self.supplied.iter().zip(&def.params) {
            if let Param::Pattern {
                node, effective, ..
            } = param
            {
                let name = identifier(&effective.open(node)?.head).ok()?;
                if name != "_" {
                    p.local.insert(name, arg.clone());
                }
            }
            p.next += 1;
        }
        Some(Data::Partial(Rc::new(p)))
    }
}

impl Driver<'_> {
    fn extend_member(
        &mut self,
        scope: CallScope<'_>,
        mut p: Rc<OpenMember>,
        arg: Data,
        site: &Node,
    ) -> Check<Data> {
        let prefix = Rc::make_mut(&mut p);
        if prefix.supplied.len() + 1 >= prefix.arity {
            return Err(mismatch(site));
        }
        prefix.local.inherit(scope.body);
        let before = self.effects.crossings;
        prefix
            .supplied
            .push(self.hidden_callback(scope.argument, arg));
        prefix
            .local
            .visible
            .enter_parameters(before, self.effects.crossings);
        prefix.bound_at.bind(self, site);
        Ok(Data::OpenMember(p))
    }
}
