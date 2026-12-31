//! §6.2–3. Specialize only after all premises have been checked.
//! A chain of direct delegations consumes no script call frames.
use super::*;
use crate::effect::nominal::syntax::{
    branch::condition::{self, Group},
    operators::Infix,
};

impl Driver<'_> {
    // An untagged return from a closed entry still has a solved type
    // at a direct method use. Its physical value alone is insufficient.
    fn fixed_input(&self, site: &Node, mut value: Data) -> Data {
        if let Data::Inferred(_, tag @ None) = &mut value
            && let Some(&b @ (Base::Int | Base::Str | Base::Bool)) =
                self.decisions.representations.get(site)
        {
            *tag = Some(b);
            #[cfg(test)]
            output_replay::grounded::consume(site, &value);
        }
        value
    }

    fn collection_element(&mut self, value: &Data, site: &Node) -> Option<Upper> {
        let Data::Record(Some(name), fields) = value else {
            return None;
        };
        let layout = self.attached.layouts.get(name)?;
        if layout.arity != 1 {
            return None;
        }
        let [field] = layout.list_slots.first()?.as_slice() else {
            return None;
        };
        self.list_element_key(fields.get(field)?, site)
    }

    fn list_element_key(&mut self, value: &Data, site: &Node) -> Option<Upper> {
        match value {
            Data::Sequence(i) => {
                let base = self.fixed_list(*i).or_else(|| self.list_tag(*i))?;
                // A homogeneous builder is evidence for a candidate, not
                // proof that all aliases share its tag. Check the selected
                // key against every write, even for a constant method.
                self.pin_list(*i, base, site).ok()?;
                Some(Upper::Scalar(base))
            }
            Data::Columns(cols) if let lists::RowShape::Record(Some(name), _) = &cols.shape => {
                Some(Upper::Nominal(self.attached.layouts.get(name)?.id))
            }
            _ => None,
        }
    }

    pub(in super::super) fn call_dictionary(
        &mut self,
        env: &Env,
        value: Data,
        method: &str,
        mut key: Data,
        site: &Node,
        call_end: &Node,
    ) -> Check<Data> {
        if method == "render"
            && let Data::Manuscript(position) = key
            && self.attached.manuscript_renderer(site).is_some()
        {
            return self.draw_manuscript(env, value, position, site);
        }
        if let Some(instance) = &env.representations {
            instance.apply_method_argument(site, &mut key);
        }
        key = self.fixed_input(site, key);
        let mut current = value;
        let mut delegate: Option<Rc<Delegate>> = None;
        // Delegation elides a checker frame, but the selected source
        // call remains part of the enclosing method's environment.
        let mut parent = self.cps.as_ref().and_then(|c| c.active);
        // Each pending pair is a strict binary operation on two verified
        // premises. Keep the right input until the left result is available.
        let mut pending = Vec::new();
        loop {
            let mut result = loop {
                let (owner, fields) = match &current {
                    Data::Record(Some(owner), fields) => {
                        (Keyed::Record(owner.as_str()), Some(fields))
                    }
                    _ => (
                        Keyed::Scalar(current.upper_tag().ok_or_else(|| mismatch(site))?),
                        None,
                    ),
                };
                let (label, named) = delegate
                    .as_ref()
                    .map_or((method, site), |d| (&d.method, &d.site));
                key = key.represented();
                let tag = self.collection_element(&key, site);
                let (entry, rule, role, base) =
                    self.attached
                        .select_with(owner, (label, named), &key, site, tag)?;
                let child = if let Some(facts) = &mut self.cps {
                    let site = delegate.as_ref().map_or(site, |d| &d.site);
                    let old = std::mem::replace(&mut facts.active, parent);
                    match entry {
                        Method::Field(field) => {
                            facts.select(site, cps::Selection::Key(field.clone()))
                        }
                        Method::Computed(id) => {
                            let body = &self.attached.bodies[*id];
                            facts.method(site, body);
                            facts.enter(&body.expr, site, true);
                        }
                    }
                    std::mem::replace(&mut facts.active, old)
                } else {
                    None
                };
                let has_needs = !rule.needs.is_empty();
                // Validate every premise once at the root, even if the
                // selected member is a constant or a field projection.
                let command = match entry {
                    Method::Computed(id) => self.attached.bodies[*id]
                        .wrapper
                        .as_ref()
                        .filter(|c| c.arity > 1)
                        .cloned(),
                    Method::Field(_) => None,
                };
                let answer = if (has_needs && delegate.is_none()) || command.is_some() {
                    let answer = self.attached.answer(&current, role, base, label, site)?;
                    #[cfg(test)]
                    if let Some(call) = self.attached.report_call(role, &current, &key, &self.cells)
                    {
                        self.dictionary_calls.push(call);
                    }
                    Some(answer)
                } else {
                    None
                };
                let body = match entry {
                    Method::Field(field) => {
                        break fields.ok_or_else(|| mismatch(site))?[field].clone();
                    }
                    Method::Computed(id) => self.attached.bodies[*id].clone(),
                };
                if let Some(cmd) = command {
                    let output = answer
                        .as_ref()
                        .and_then(|a| a.value)
                        .ok_or_else(|| mismatch(site))?;
                    self.command_argument(&mut key, &cmd, output, site)?;
                }
                let height = answer.map(|a| a.height);
                let reenter = match self.check_method_body(&body)? {
                    Calls::Delegate(plan) => {
                        let fields = fields.ok_or_else(|| mismatch(site))?;
                        if let Some(field) = &plan.key_field {
                            key = fields.get(field).ok_or_else(|| unsupported(site))?.clone();
                        }
                        current = fields
                            .get(&plan.field)
                            .ok_or_else(|| unsupported(site))?
                            .clone();
                        parent = child;
                        delegate = Some(plan);
                        continue;
                    }
                    Calls::Combine(plan) => {
                        let fields = fields.ok_or_else(|| mismatch(site))?;
                        let right = fields
                            .get(&plan.right.field)
                            .ok_or_else(|| unsupported(site))?
                            .clone();
                        let left = fields
                            .get(&plan.left.field)
                            .ok_or_else(|| unsupported(site))?
                            .clone();
                        pending.push(Pending::Right(plan.clone(), right, key.clone(), child));
                        current = left;
                        parent = child;
                        delegate = Some(plan.left.clone());
                        continue;
                    }
                    Calls::Text(code) => {
                        let Data::Scalar(Base::Str, expr) = &key else {
                            return Err(mismatch(site));
                        };
                        break code.apply(self, expr, None)?;
                    }
                    Calls::Leaf => false,
                    Calls::MayReenter => true,
                };
                let height = match height {
                    Some(h) => h,
                    None if has_needs && reenter => {
                        self.attached
                            .answer(&current, role, base, label, site)?
                            .height
                    }
                    None => 0,
                };

                let mut local = Env::default();
                local.inherit(env);
                local.insert(body.receiver.clone(), current);
                if body.argument != "_" {
                    local.insert(body.argument.clone(), key);
                }
                let old = self
                    .cps
                    .as_mut()
                    .and_then(|c| std::mem::replace(&mut c.active, child));
                let result =
                    self.run_member(&body, &mut local, reenter.then_some(height), site, call_end);
                if let Some(c) = &mut self.cps {
                    c.active = old;
                }
                break result?;
            };
            loop {
                match pending.pop() {
                    Some(Pending::Right(plan, right, saved, owner)) => {
                        pending.push(Pending::Apply(plan.op, result));
                        current = right;
                        key = saved;
                        parent = owner;
                        delegate = Some(plan.right.clone());
                        break;
                    }
                    Some(Pending::Apply(op, left)) => {
                        result = self.binary(left, op, result, site, None)?;
                    }
                    None => return Ok(result),
                }
            }
        }
    }

    pub(in super::super) fn call_unary(
        &mut self,
        scope: apply::CallScope<'_>,
        value: Data,
        method: &str,
        args: UnaryArgs,
        site: &Node,
        call_end: &Node,
    ) -> Check<Data> {
        let (signature, _) = self
            .attached
            .signature(method, site)
            .ok_or_else(|| unsupported(site))?;
        self.selected_unary(
            scope,
            value,
            (signature.clone(), method),
            args,
            site,
            call_end,
        )
    }

    pub(in super::super) fn display_record(
        &mut self,
        value: &Data,
        signature: Arc<Signature>,
        site: &Node,
    ) -> Check<Expr> {
        let env = Env::default();
        let text = self.selected_unary(
            apply::CallScope::direct(&env),
            value.clone(),
            (signature, "show"),
            UnaryArgs::None,
            site,
            site,
        )?;
        text.require(Base::Str, site)
    }

    fn unary_receiver(&mut self, value: &Data, site: &Node) -> Option<ReceiverKey> {
        Some(match value {
            Data::Record(Some(owner), _) => {
                ReceiverKey::Nominal(self.attached.layouts.get(owner)?.id, owner.as_str().into())
            }
            Data::Record(None, fields) => {
                let mut names: Vec<_> = fields
                    .iter()
                    .filter_map(|(key, value)| {
                        (!matches!(value, Data::Optional(_))).then_some(key.clone())
                    })
                    .collect();
                names.sort_unstable();
                ReceiverKey::Record(names.into())
            }
            Data::Sequence(_) | Data::Columns(_) => {
                ReceiverKey::List(self.list_element_key(value, site)?)
            }
            _ => ReceiverKey::Scalar(value.upper_tag()?),
        })
    }

    fn selected_unary(
        &mut self,
        scope: apply::CallScope<'_>,
        value: Data,
        (signature, method): (Arc<Signature>, &str),
        args: UnaryArgs,
        site: &Node,
        call_end: &Node,
    ) -> Check<Data> {
        let env = scope.body;
        let value = match value {
            Data::Sequence(i) if let Some(base) = self.list_receiver_base(env, site) => {
                Data::Sequence(self.pin_list(i, base, site)?)
            }
            value => self.fixed_input(site, value),
        };
        let input = self
            .unary_receiver(&value, site)
            .ok_or_else(|| mismatch(site))?;
        let instance = signature.unary_instance(&input).map_err(|err| {
            if let Some(member) = MemberSite::read(site) {
                signature.unary_error(&input, &member, err, site)
            } else {
                unsupported(site)
            }
        })?;
        for parent in self.attached.inherited(&signature.name) {
            parent.unary_instance(&input).map_err(|issue| match issue {
                Selection::Ambiguous => error(site, Cause::Ambiguous(parent.name.clone())),
                _ => error(site, Cause::Unknown(parent.name.clone())),
            })?;
            if matches!(input, ReceiverKey::Nominal(..)) {
                self.attached
                    .answer(&value, parent.id, InputKey::Unary, &parent.name, site)?;
            }
        }
        let (_, id) = instance
            .methods
            .iter()
            .find(|(label, _)| label.name == method)
            .ok_or_else(|| unsupported(site))?;
        let body = self.attached.bodies[*id].clone();
        if let Some(facts) = &mut self.cps {
            if self.attached.standard_display && signature.name == "Display" {
                facts.display(site, self.bundled.in_console(site), Some(&body));
            } else {
                facts.method(site, &body);
            }
        }
        let height = if body.needs.is_empty() {
            0
        } else {
            self.attached
                .answer(&value, signature.id, InputKey::Unary, method, site)?
                .height
        };
        let calls = self.check_method_body(&body)?;
        if let (
            Calls::Text(code),
            UnaryArgs::Pair(Data::Scalar(Base::Str, left), Data::Scalar(Base::Str, right)),
        ) = (&calls, &args)
        {
            return code.apply(self, left, Some(right));
        }
        let reenter = matches!(calls, Calls::MayReenter);
        let mut local = Env::default();
        local.inherit(env);
        local.insert(body.receiver.clone(), value.represented());
        match args {
            UnaryArgs::Pair(left, right) => {
                let other = body.second.as_ref().ok_or_else(|| unsupported(site))?;
                for (name, value) in [(&body.argument, left), (other, right)] {
                    if name != "_" {
                        let value = self.member_value(&body, value, site)?;
                        local.insert(name.clone(), value);
                    }
                }
            }
            UnaryArgs::None
                if body.second.is_none() && body.ordinary.is_none() && !body.receiver_input =>
            {
                ()
            }
            UnaryArgs::One(value) if body.receiver_input => {
                let value = match (&input, value) {
                    (ReceiverKey::List(element), Data::Sequence(i))
                        if self.known_empty(i) && self.fixed_list(i).is_none() =>
                    {
                        match element {
                            Upper::Scalar(b) => Data::Sequence(self.pin_list(i, *b, call_end)?),
                            Upper::Nominal(id) => {
                                let (name, _) = self
                                    .attached
                                    .layout_by_id(*id)
                                    .ok_or_else(|| mismatch(call_end))?;
                                self.empty_record_list(name.to_string(), call_end)?
                            }
                        }
                    }
                    (ReceiverKey::Nominal(_, name), v) if !self.casts.is_empty() => self
                        .enter_inferred(v, &rows::Expected::Name(name.clone()), false, call_end)?,
                    (_, v) => v,
                };
                // Even an ignored argument must have the selected receiver
                // type. The specialized script can see a closed input where
                // the generic method retained a dictionary demand.
                if !matches!(value, Data::Never(_))
                    && self.unary_receiver(&value, call_end).as_ref() != Some(&input)
                {
                    return Err(mismatch(call_end));
                }
                if body.argument != "_" {
                    local.insert(body.argument.clone(), value);
                }
            }
            UnaryArgs::One(value) => {
                let input = body.ordinary.as_ref().ok_or_else(|| unsupported(site))?;
                let arg = input.bind(self, scope.argument, value, call_end)?;
                if body.argument != "_" {
                    local.insert(body.argument.clone(), arg);
                }
            }
            _ => return Err(unsupported(site)),
        }
        if let Some(c) = &mut self.cps {
            c.enter(&body.expr, site, true);
        }
        let result = self.run_member(&body, &mut local, reenter.then_some(height), site, call_end);
        if let Some(c) = &mut self.cps {
            c.leave();
        }
        result
    }

    fn run_member(
        &mut self,
        body: &Body,
        local: &mut Env,
        reenter: Option<usize>,
        site: &Node,
        call_end: &Node,
    ) -> Check<Data> {
        let first = self.effects.pending();
        // Selection errors point at the method. Only the final
        // argument establishes whether the application is in tail position.
        let result = if let Some(height) = reenter {
            self.dictionary_body(body, height, local, call_end)?
        } else {
            self.call_body(local, &body.expr)?
        };
        self.effects.locate_sends(first, &body.expr, site);
        self.member_value(body, result, site)
    }

    fn member_value(&mut self, body: &Body, result: Data, site: &Node) -> Check<Data> {
        if let Output::Sequence(kind, base) = body.output {
            if matches!(result, Data::Never(_)) {
                return Ok(result);
            }
            let Data::Sequence(i) = self.list_input(result) else {
                return Err(mismatch(site));
            };
            let slot = self.pin_list(i, base, site)?;
            // A list view cannot remove array capabilities from any
            // other use of the receiver's field (§4b.1).
            let slot = if kind == arrays::Container::List {
                let view = self.copy_list(slot);
                self.pin_list(view, base, site)?
            } else {
                slot
            };
            self.arrays.observe(
                slot,
                site.clone(),
                kind == arrays::Container::List,
                kind == arrays::Container::Array,
            );
            return Ok(Data::Sequence(slot));
        }
        let Output::Direct(Column::Fixed(target)) = body.output else {
            return Ok(result);
        };
        let result = self.scalar_input(result, site);
        if matches!(result, Data::Never(_)) || matches!(result,Data::Scalar(from,_) if from==target)
        {
            return Ok(result);
        }
        let expr = match result {
            Data::Scalar(from, expr) if from.below(target) => {
                Expr::Ascribe(Union::atom(target), Box::new(expr))
            }
            other => other.require(target, site)?,
        };
        Ok(self.store(target, expr))
    }
}

// ScriptRows.Prerequisites.delegate. The open graph has already
// checked the invocation. Eliminate the forwarding frame only for a
// direct projection of the child inputs and the same associated result.
pub(in super::super) struct Delegate {
    site: Node,
    pub field: String,
    pub method: String,
    pub key_field: Option<String>,
    #[cfg(test)]
    pub premise: usize,
}

pub(in super::super) struct Combine {
    left: Rc<Delegate>,
    right: Rc<Delegate>,
    op: Infix,
}

enum Pending {
    Right(Rc<Combine>, Data, Data, Option<usize>),
    Apply(Infix, Data),
}

impl Catalog {
    pub(in super::super) fn delegate(
        &self,
        d: &Driver<'_>,
        body: &Body,
        sites: &[Node],
    ) -> Option<Calls> {
        if body.needs.is_empty() || body.wrapper.is_some() {
            return None;
        }
        let ns = body.expr.children().collect::<Vec<_>>();
        if let [site] = sites {
            return self.projection(body, site, &ns).map(Calls::Delegate);
        }
        // No handler boundary, coercion, short circuit or dispatch on
        // a user operator may be erased by the postorder traversal.
        if sites.len() != 2 || !body.declared.is_empty() || !body.projected.is_empty() {
            return None;
        }
        let Group::Binary(op, a, b) = condition::parse_in(d.lib, d.link, &ns, &body.expr).ok()?
        else {
            return None;
        };
        match (op, body.output) {
            (Infix::Add, Output::Direct(Column::Fixed(Base::Str | Base::Int)))
            | (Infix::Sub | Infix::Mul, Output::Direct(Column::Fixed(Base::Int))) => (),
            _ => return None,
        }
        let operand = |g: Group<'_>| {
            let Group::Operand(nodes) = g else {
                return None;
            };
            let site = nodes.get(2)?;
            if !sites.contains(site) {
                return None;
            }
            let plan = self.projection(body, site, nodes)?;
            plan.key_field.is_none().then_some(plan)
        };
        let left = operand(*a)?;
        let right = operand(*b)?;
        if left.field == right.field {
            return None;
        }
        Some(Calls::Combine(Rc::new(Combine { left, right, op })))
    }

    fn projection(&self, body: &Body, site: &Node, ns: &[Node]) -> Option<Rc<Delegate>> {
        let [recv, field, method, tail] = ns else {
            return None;
        };
        if method != site
            || recv.kind() != K::IdentifierExpression
            || identifier(recv).ok()? != body.receiver
            || field.kind() != K::FieldTail
            || method.kind() != K::FieldTail
            || !matches!(tail.kind(), K::CallTail | K::MlArgument)
        {
            return None;
        }
        let key = one(tail, K::OperatorChain).ok()?;
        let method = identifier(method).ok()?;
        let field = identifier(field).ok()?;
        let (role, _) = self.signature(&method, site)?;
        let fields = self.layouts.get(&body.owner)?.fields.as_ref()?;
        let parameter = |field: &str| {
            let (_, Column::Parameter(i)) = fields.iter().find(|(name, _)| name == field)? else {
                return None;
            };
            (fields
                .iter()
                .filter(|(_, col)| *col == Column::Parameter(*i))
                .count()
                == 1)
                .then_some(*i)
        };
        let i = parameter(&field)?;
        let (input, key_field) = if let Ok(arg) = one(&key, K::IdentifierExpression) {
            if body.argument == "_" || identifier(&arg).ok()? != body.argument {
                return None;
            }
            let input = match body.input {
                Input::Key(InputKey::Fixed(key)) => PremiseKey::Fixed(key),
                Input::Key(InputKey::Nominal(id)) => PremiseKey::Nominal(id),
                _ => return None,
            };
            (input, None)
        } else {
            let [recv, field] = children(&key, [K::IdentifierExpression, K::FieldTail]).ok()?;
            if identifier(&recv).ok()? != body.receiver {
                return None;
            }
            let name = identifier(&field).ok()?;
            (PremiseKey::Parameter(parameter(&name)?), Some(name))
        };
        let j = body
            .needs
            .iter()
            .position(|n| n.role.id == role.id && n.param == i && n.key == input)?;
        // The child returns the exact representation required here.
        // Numeric widening still needs the enclosing method's conversion.
        let need = &body.needs[j];
        let unchanged = match (body.output, need.upper) {
            (Output::Child(i), _) => i == need.group,
            (Output::Nominal(a), Some(Upper::Nominal(b))) => a == b,
            (Output::Direct(Column::Fixed(a)), Some(Upper::Scalar(b))) => {
                a == b && !matches!(b, Base::Float | Base::Rat)
            }
            _ => false,
        };
        if !unchanged {
            return None;
        }
        Some(Rc::new(Delegate {
            site: site.clone(),
            field,
            method,
            key_field,
            #[cfg(test)]
            premise: j,
        }))
    }
}
