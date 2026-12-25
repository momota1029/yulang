//! §5.2–5.5, Fresh.ScriptHandlerState. Only the scrutinee runs inside
//! the delimiter. All other parameters are arguments of the arms.
use super::super::super::branch::condition::{self, SavedGroup};
use super::*;
use bindings::Param;
mod context;

#[derive(Default)]
pub(super) struct Parameters {
    action: usize,
    others: Vec<Param>,
    names: Vec<String>,
}

impl Parameters {
    pub(super) fn unary(&self) -> bool {
        self.others.is_empty()
    }

    pub(super) fn new(
        params: &[Param],
        action: usize,
        bound: &std::collections::HashSet<String>,
        target: &str,
    ) -> Self {
        if params.len() == 1 {
            return Self::default();
        }
        let mut names: Vec<_> = bound
            .iter()
            .filter(|k| k.as_str() != target)
            .cloned()
            .collect();
        names.sort_unstable();
        let mut others = Vec::with_capacity(params.len() - 1);
        others.extend_from_slice(&params[..action]);
        others.extend_from_slice(&params[action + 1..]);
        Self {
            action,
            others,
            names,
        }
    }
}

// Names are in the same order at every call. A tuple argument can
// contribute several registers, including none for the unit value.
pub(super) type Layout = Rc<[(String, Data)]>;

// A total conditional passes its chosen value through unchanged.
// An omitted else instead wraps the value in an option.
pub(super) fn tail_sites(
    body: &Node,
    params: &Parameters,
) -> Option<Rc<std::collections::HashSet<Node>>> {
    let mut sites = std::collections::HashSet::new();
    let mut todo = vec![body.clone()];
    while let Some(expr) = todo.pop() {
        let Ok(body) = condition::body(expr) else {
            continue;
        };
        let Ok(chain) = strip(&body) else { continue };
        if let Ok(test) = single(&chain)
            && test.kind() == K::IfExpression
            && let Ok((arms, Some(other))) = control::branches(&test, |_, body| Ok(body))
        {
            todo.extend(arms);
            todo.push(other);
        } else if let Some(site) = direct_tail(&chain, params) {
            sites.insert(site);
        }
    }
    (!sites.is_empty()).then(|| Rc::new(sites))
}

// A whole result can pass through a tail call without opening it.
// Count arguments, since a single C tail can also apply the result.
fn direct_tail(chain: &Node, params: &Parameters) -> Option<Node> {
    let mut arity = params.others.len() + 1;
    let mut parts = chain.children();
    parts.next().filter(value_name)?;
    let mut end = None;
    for part in parts {
        let supplied = match part.kind() {
            K::PathTail => continue,
            K::MlArgument | K::ColonApplicationTail => 1,
            K::CallTail => part.children().count().max(1),
            _ => return None,
        };
        arity = arity.checked_sub(supplied)?;
        end = Some(part);
    }
    end.filter(|_| arity == 0)
}

#[derive(Clone)]
pub(super) enum Action<G> {
    Argument(Node),
    Pipe(G, Node),
}

impl Action<&dyn apply::Pipe> {
    // Both forms of §3.9 must recognize a direct call of the
    // continuation before opening another copy of the handler.
    fn call(&self) -> Option<(Node, Node)> {
        let (head, arg) = self.operands()?;
        Self::resume_call(head, arg)
    }

    fn resume_call(head: Node, arg: Node) -> Option<(Node, Node)> {
        // A locally bound nullfix operator is a value too. Look it up
        // before deciding to compile another copy of the handler.
        let name = if head.kind() == K::ParenthesizedExpression {
            one_value_name(&strip(&single(&head).ok()?).ok()?).ok()?
        } else {
            head
        };
        (value_name(&name) && tokens(&name).count() == 1).then_some((name, arg))
    }

    fn operands(&self) -> Option<(Node, Node)> {
        let mut chain = match self {
            Self::Argument(n) => strip(&condition::body(n.clone()).ok()?).ok()?,
            Self::Pipe(group, _) => match group.operands()? {
                [f, x] => return Some((f.clone(), x.clone())),
                [n] if n.kind() == K::ParenthesizedExpression => strip(&single(n).ok()?).ok()?,
                _ => return None,
            },
        };
        while let Some(block) = chain
            .first_child()
            .filter(|n| n.kind() == K::BracedStatementBlockExpression && n.next_sibling().is_none())
        {
            if record_literal(&block) {
                return None;
            }
            chain = strip(&condition::body(block).ok()?).ok()?;
        }
        let mut parts = chain.children();
        let pair = (parts.next()?, parts.next()?);
        parts.next().is_none().then_some(pair)
    }
}

// Bound arguments are values. A supplied computation retains its
// lexical environment until the application is saturated (§3.3, §5.5c).
#[derive(Clone, Default)]
pub(in super::super) struct Bound {
    pub(super) local: Env,
    group: Option<Rc<Fields>>,
    pub(super) arms: Option<(Visibility, Rc<Permission>)>,
    pub(super) delayed: Option<(Action<Rc<SavedGroup>>, Rc<Env>)>,
    pub(in super::super) next: usize,
    pub(in super::super) weak: Option<usize>,
    computation: Option<usize>,
}

impl Bound {
    pub(in super::super) fn capture(captured: &Env, group: Option<Rc<Fields>>) -> Self {
        let mut bound = Self {
            group,
            ..Self::default()
        };
        bound.local.names.clone_from(&captured.names);
        bound.local.visible.capture_scopes(captured);
        bound
    }

    pub(super) fn same_arms(&self, other: &Self, effects: &Effects) -> bool {
        let fresh = |b: &Self| {
            b.next == 0 && b.weak.is_none() && b.delayed.is_none() && b.local.names.is_empty()
        };
        fresh(self)
            && fresh(other)
            && matches!((&self.arms, &other.arms),
            (Some((a, p)), Some((b, q))) if p == q && effects.same_visibility(a, b))
    }

    fn enter(bound: Option<Rc<Self>>, caller: &Env) -> Self {
        let mut b = bound.map(Rc::unwrap_or_clone).unwrap_or_default();
        if let Some(group) = b.group.take() {
            b.local.peers = Some(Rc::new(apply::Partial::peers(group, &b.local)));
        }
        b.local.inherit(caller);
        if let Some((origin, mask)) = &b.arms {
            b.local.visible.clone_from(origin);
            b.local.visible.expose(&caller.visible, mask);
        }
        b
    }
}

impl Driver<'_> {
    pub(in super::super) fn pipe_handler(
        &mut self,
        env: &mut Env,
        spec: Rc<Template>,
        bound: Option<Rc<Bound>>,
        site: &Node,
        left: &dyn apply::Pipe,
    ) -> Check<Data> {
        self.handler_item(env, spec, bound, site, Action::Pipe(left, site.clone()))
    }

    pub(in super::super) fn handler_argument(
        &mut self,
        env: &mut Env,
        spec: Rc<Template>,
        bound: Option<Rc<Bound>>,
        site: &Node,
        node: Node,
    ) -> Check<Data> {
        self.handler_item(env, spec, bound, site, Action::Argument(node))
    }

    fn handler_item(
        &mut self,
        env: &mut Env,
        spec: Rc<Template>,
        bound: Option<Rc<Bound>>,
        site: &Node,
        item: Action<&dyn apply::Pipe>,
    ) -> Check<Data> {
        let entry = spec.queue.is_some() && bound.is_none();
        let mut b = Bound::enter(bound, env);
        if b.next == spec.parameters.action {
            b.computation = self.advance_weak(&mut b.weak);
            b.next += 1;
            if !entry && b.next <= spec.parameters.others.len() {
                let saved = match item {
                    Action::Argument(n) => Action::Argument(n),
                    Action::Pipe(group, site) => Action::Pipe(Rc::new(group.save()), site),
                };
                b.delayed = Some((saved, Rc::new(env.clone())));
                return Ok(Data::Handler(spec, Some(Rc::new(b))));
            }
            return self.finish_handler(env, spec, b, Some(item), site);
        }
        let value = match item {
            Action::Argument(n) => self.argument_value(env, n)?,
            Action::Pipe(group, _) => group.evaluate(self, env, site)?.protected(env),
        };
        self.state_argument(env, &spec, &mut b, value, site)?;
        if b.next <= spec.parameters.others.len() {
            return Ok(Data::Handler(spec, Some(Rc::new(b))));
        }
        self.finish_handler(env, spec, b, None, site)
    }

    pub(in super::super) fn invoke_handler(
        &mut self,
        env: &mut Env,
        spec: Rc<Template>,
        bound: Option<Rc<Bound>>,
        rest: &mut &[Node],
        site: &Node,
    ) -> Check<Data> {
        let last = if spec.queue.is_some() && bound.is_none() {
            0
        } else {
            spec.parameters.others.len()
        };
        let mut b = Bound::enter(bound, env);
        let mut action = None;
        let mut end = site;
        while b.next <= last {
            let Some((tail, more)) = rest.split_first().filter(|(n, _)| {
                matches!(
                    n.kind(),
                    K::CallTail | K::MlArgument | K::ColonApplicationTail
                )
            }) else {
                if let Some(node) = action {
                    b.delayed = Some((Action::Argument(node), Rc::new(env.clone())));
                }
                return Ok(Data::Handler(spec, Some(Rc::new(b))));
            };
            *rest = more;
            end = tail;
            let mut args = tail.children().peekable();
            loop {
                if b.next > last {
                    let mut result =
                        self.finish_handler(env, spec, b, action.map(Action::Argument), tail)?;
                    for arg in args {
                        result = self.single_argument(env, result, arg, tail)?;
                    }
                    return Ok(result);
                }
                let arg = args.next();
                if b.next == spec.parameters.action {
                    action = arg;
                    b.computation = self.advance_weak(&mut b.weak);
                    b.next += 1;
                } else {
                    let value = match arg {
                        Some(n) => self.argument_value(env, n)?,
                        None => Data::unit(),
                    };
                    self.state_argument(env, &spec, &mut b, value, tail)?;
                }
                if args.peek().is_none() {
                    break;
                }
            }
        }
        self.finish_handler(env, spec, b, action.map(Action::Argument), end)
    }

    fn state_argument(
        &mut self,
        origin: &Env,
        spec: &Template,
        b: &mut Bound,
        value: Data,
        site: &Node,
    ) -> Check<()> {
        let params = &spec.parameters;
        let param = params
            .others
            .get(b.next - usize::from(b.next > params.action))
            .ok_or_else(|| error(site, Cause::Arity))?;
        let input = self.advance_weak(&mut b.weak);
        let value = self.weak_use(input, true, value, site)?;
        let entered = self.effects.crossings;
        match param {
            Param::Unit if matches!(&value, Data::Tuple(t) if t.is_empty()) => (),
            Param::Unit => return Err(mismatch(site)),
            Param::Pattern { node, .. } => {
                self.parameter(&mut b.local, origin, node, value, site)?
            }
        }
        b.local
            .visible
            .enter_parameters(entered, self.effects.crossings);
        b.next += 1;
        Ok(())
    }

    fn finish_handler(
        &mut self,
        caller: &Env,
        spec: Rc<Template>,
        b: Bound,
        action: Option<Action<&dyn apply::Pipe>>,
        site: &Node,
    ) -> Check<Data> {
        let mut local = b.local;
        local.position = spec.position;
        let (action, env) = match b.delayed {
            Some((Action::Argument(arg), ref saved)) => {
                (Some(Action::Argument(arg)), saved.as_ref())
            }
            Some((Action::Pipe(ref group, node), ref saved)) => (
                Some(Action::Pipe(group.as_ref() as &dyn apply::Pipe, node)),
                saved.as_ref(),
            ),
            None => (action, caller),
        };
        if let Some(call) = action
            .as_ref()
            .and_then(|a| a.reinstallation(self, env, &spec))
        {
            let k = call.k;
            // Stage every argument before any of the destinations
            // are overwritten, even on a tail transfer.
            let mut args = Vec::new();
            for (name, dest) in k.state.iter() {
                let value = local.names.remove(name).ok_or_else(|| mismatch(site))?;
                self.rebind(dest, value, &mut args, env, site)?;
            }
            let (reply, begin) = self.reply(env, k, call.argument, site)?;
            if begin.is_some()
                && let Some(c) = &mut self.cps
                && let Some(Action::Argument(node)) = &action
            {
                c.reply(node);
            }
            let install = reply::Install {
                args: args.into(),
                begin,
                context: call.context,
            };
            let v = self.resume(env, k, reply, Some(install), site)?;
            return self.weak_use(b.weak, false, v, site);
        }
        // A glob grants every effect, so it leaves nothing to protect.
        let grant = match &spec.argument_row {
            Some(row) => Some(self.effects.catalog.permission(row)?),
            None => None,
        }
        .filter(|grant| matches!(grant, Permission::Only(_)))
        .map(Rc::new);
        let entered = self.effects.crossings;
        if grant.is_some() {
            // One identity for the action, one for the replies which the
            // arms place inside a new installation of this handler.
            self.effects.crossings += 2;
            local
                .visible
                .enter_parameters(entered, self.effects.crossings);
        }
        let value = self.enter_handler(env, local, spec, site, |d, e| {
            if let Some(grant) = grant
                && let Some(&owner) = d.effects.active.last()
            {
                e.visible.cross_action(owner, entered + 1, &grant);
                d.effects.boundaries.insert(
                    owner,
                    reply::Crossing {
                        action: entered + 1,
                        reply: entered + 2,
                        grant,
                    },
                );
            }
            let v = match action {
                Some(Action::Argument(arg)) => d.expr(e, &arg)?,
                Some(Action::Pipe(group, node)) => group.evaluate(d, e, &node)?,
                None => Data::unit(),
            };
            d.weak_use(b.computation, true, v, site)
        })?;
        self.weak_use(b.weak, false, value, site)
    }

    fn enter_handler(
        &mut self,
        env: &Env,
        mut local: Env,
        spec: Rc<Template>,
        site: &Node,
        action: impl FnOnce(&mut Self, &mut Env) -> Check<Data>,
    ) -> Check<Data> {
        if self.depth >= 64 {
            return Err(unsupported(site));
        }
        // Stage inputs before the action, even if there is no normal exit.
        if spec.queue.is_some() && !local.names.is_empty() {
            return Err(unsupported(site));
        }
        for name in spec
            .parameters
            .names
            .iter()
            .filter(|_| spec.queue.is_none())
        {
            let v = local.names.get_mut(name).ok_or_else(|| unsupported(site))?;
            let mut left = PRODUCT_LIMIT;
            self.stage_state(v, site, &mut left, 0)?;
        }
        if let Some(scheme) = spec.definition.as_ref().and_then(|f| f.inferred.get()) {
            self.callback_layout(&mut local, &scheme.callback_sources, site)?;
        }
        self.depth += 1;
        let result = self.install(env, local, spec, site, action);
        self.depth -= 1;
        result
    }

    // A callback may be needed on the first request, before the action
    // returns. Pack its captures now. Its permission and argument checks
    // belong to the parameter, separately from the VM closure.
    fn stage_state(
        &mut self,
        value: &mut Data,
        site: &Node,
        left: &mut usize,
        depth: usize,
    ) -> Check<()> {
        // A shared record can have distinct replacements at every
        // occurrence. Bound the expanded layout as for recursive calls.
        match value {
            Data::Record(_, fields) => {
                if depth > PRODUCT_DEPTH || fields.len() > *left {
                    return Err(unsupported(site));
                }
                *left -= fields.len();
                let mut entries: Vec<_> = Rc::make_mut(fields).iter_mut().collect();
                entries.sort_unstable_by_key(|(label, _)| *label);
                for (_, v) in entries {
                    self.stage_state(v, site, left, depth + 1)?;
                }
            }
            Data::Tuple(items) => {
                for item in Rc::make_mut(items) {
                    self.stage_state(item, site, left, depth + 1)?;
                }
            }
            Data::Callback(f) => {
                let Port::Closure(slot) = self.port(f.callee.clone(), site)? else {
                    return Err(unsupported(site));
                };
                Rc::make_mut(f).callee = Data::Closure(slot);
            }
            _ => *value = self.snapshot(value, site)?,
        }
        Ok(())
    }

    // Allocate only after the end of the action. These cells belong to
    // the caller snapshot on non-tail returns, never to the frozen action.
    pub(super) fn arm_parameters(
        &mut self,
        local: &mut Env,
        spec: &Rc<Template>,
        owner: usize,
        site: &Node,
    ) -> Check<(Layout, Box<[Option<usize>]>)> {
        if let Some(entry) = &spec.queue {
            let state = Data::Queue(self.opaque(Kind::Queue(owner, entry.operation)));
            local.insert(entry.queue.clone(), state.clone());
            local.insert(
                entry.function.clone(),
                Data::Handler(spec.clone(), Some(Rc::default())),
            );
            return Ok((Rc::from([(entry.queue.clone(), state)]), Box::new([None])));
        }
        if spec.parameters.others.is_empty() {
            return Ok(Default::default());
        }
        let names = &spec.parameters.names;
        let mut initial = Vec::new();
        for name in names {
            let value = local.names.get_mut(name).ok_or_else(|| unsupported(site))?;
            self.arm_slots(value, &mut initial, site)?;
        }
        if let Some(f) = spec.definition.as_ref()
            && let Some(scheme) = f.inferred.get()
        {
            self.prepare_fresh(local, &f.body, &scheme.fresh_callbacks, site)?;
        }
        let layout = names
            .iter()
            .map(|name| (name.clone(), local.names[name].clone()))
            .collect();
        Ok((layout, initial.into()))
    }

    fn arm_slots(
        &mut self,
        value: &mut Data,
        initial: &mut Vec<Option<usize>>,
        site: &Node,
    ) -> Check<()> {
        let source = match value {
            Data::Closure(from) if self.effects.routed(*from) => {
                initial.push(Some(*from));
                *from = self.copy_closure(*from, site)?;
                return Ok(());
            }
            Data::Callback(f) => {
                let Data::Closure(from) = f.callee else {
                    return Err(unsupported(site));
                };
                initial.push(Some(from));
                Rc::make_mut(f).callee = Data::Closure(self.copy_closure(from, site)?);
                return Ok(());
            }
            Data::Record(_, fields) => {
                // ArmState.restore. The snapshot and every rebind
                // follow these same labels, independent of hash order.
                let mut entries: Vec<_> = Rc::make_mut(fields).iter_mut().collect();
                entries.sort_unstable_by_key(|(label, _)| *label);
                for (_, item) in entries {
                    self.arm_slots(item, initial, site)?;
                }
                return Ok(());
            }
            Data::Tuple(items) => {
                for item in Rc::make_mut(items) {
                    self.arm_slots(item, initial, site)?;
                }
                return Ok(());
            }
            Data::Scalar(_, Expr::Read(i)) | Data::Inferred(Expr::Read(i), _) => {
                Port::Scalar(*i - 1, ScalarTag::Upper(None))
            }
            Data::Sequence(i) => Port::Sequence(*i),
            Data::Pending(i) => Port::Pending(*i),
            _ => return Err(unsupported(site)),
        };
        let from = source.slot().unwrap();
        initial.push(Some(from));
        *value = self.copy_port(source, Expr::Read(from + 1)).data(None);
        Ok(())
    }

    fn rebind(
        &mut self,
        dest: &Data,
        value: Data,
        args: &mut Vec<usize>,
        env: &Env,
        site: &Node,
    ) -> Check<()> {
        let to = match dest {
            Data::Closure(to) if self.effects.fresh.contains_key(&self.effects.origin(*to)) => {
                args.push(self.fresh_argument(*to, value, env, false, site)?);
                return Ok(());
            }
            Data::Closure(to) if self.effects.routed(*to) => {
                args.push(self.route_argument(*to, value, None, site)?);
                return Ok(());
            }
            Data::Callback(original) => {
                let Data::Callback(next) = value else {
                    return Err(mismatch(site));
                };
                let (Data::Closure(to), Data::Closure(from)) = (&original.callee, &next.callee)
                else {
                    return Err(unsupported(site));
                };
                // ScriptPermission.forward_same. Repeating this contract
                // must neither erase a denial nor change the target table.
                if !original.interchangeable(&next, env, &self.effects)
                    || !self.effects.accepts_callback(*to, *from)
                {
                    return Err(unsupported(site));
                }
                let staged = self.copy_closure(*from, site)?;
                self.steps.push(Step::Set {
                    to: staged,
                    from: *from,
                });
                args.push(staged);
                return Ok(());
            }
            Data::Queue(to) => {
                let Data::Queue(from) = value else {
                    return Err(mismatch(site));
                };
                let kind = Event::kind(&self.publish, *to);
                if Event::kind(&self.publish, from) != kind {
                    return Err(mismatch(site));
                }
                let staged = self.opaque(kind);
                self.steps.push(Step::Set { to: staged, from });
                args.push(staged);
                return Ok(());
            }
            Data::Record(owner, fields) => {
                let Data::Record(other, vs) = value else {
                    return Err(mismatch(site));
                };
                if owner != &other || fields.len() != vs.len() {
                    return Err(mismatch(site));
                }
                let mut entries: Vec<_> = fields.iter().collect();
                entries.sort_unstable_by_key(|(label, _)| *label);
                for (label, d) in entries {
                    let v = vs.get(label).ok_or_else(|| mismatch(site))?;
                    self.rebind(d, v.clone(), args, env, site)?;
                }
                return Ok(());
            }
            Data::Tuple(items) => {
                let Data::Tuple(vs) = value else {
                    return Err(mismatch(site));
                };
                if items.len() != vs.len() {
                    return Err(error(site, Cause::Arity));
                }
                for (d, v) in items.iter().zip(vs.iter()) {
                    self.rebind(d, v.clone(), args, env, site)?;
                }
                return Ok(());
            }
            Data::Inferred(Expr::Read(i), _) => *i - 1,
            Data::Sequence(i) | Data::Pending(i) => *i,
            _ => return Err(unsupported(site)),
        };
        args.push(self.stage_argument(value, to, site)?);
        Ok(())
    }
}
