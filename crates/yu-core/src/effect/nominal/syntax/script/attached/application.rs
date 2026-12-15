//! §6.2–3. Specialize only after all premises have been checked.
//! A chain of direct delegations consumes no script call frames.
use super::*;

impl Driver<'_> {
    pub(in super::super) fn call_dictionary(
        &mut self,
        env: &Env,
        value: Data,
        method: &str,
        mut key: Data,
        site: &Node,
        call_end: &Node,
    ) -> Check<Data> {
        let mut current = value;
        let mut delegate: Option<Rc<Delegate>> = None;
        let (body, reenter, height) = loop {
            let Data::Record(Some(owner), fields) = &current else {
                return Err(mismatch(site));
            };
            let label = delegate.as_ref().map_or(method, |d| &d.method);
            key = key.represented();
            let (entry, rule, role, base) = self.attached.select(owner, label, &key, site)?;
            let pending = !rule.needs.is_empty();
            // Validate every premise once at the root, even if the
            // selected member is a constant or a field projection.
            let height = if pending && delegate.is_none() {
                let height = self.attached.height(&current, role, base, label, site)?;
                #[cfg(test)]
                if let Some(call) = self.attached.report_call(role, &current, &key, &self.cells) {
                    self.dictionary_calls.push(call);
                }
                Some(height)
            } else {
                None
            };
            let body = match entry {
                Method::Field(field) => return Ok(fields[field].clone()),
                Method::Computed(id) => self.attached.bodies[*id].clone(),
            };
            let reenter = match self.check_method_body(&body)? {
                Calls::Delegate(plan) => {
                    if let Some(field) = &plan.key_field {
                        key = fields.get(field).ok_or_else(|| unsupported(site))?.clone();
                    }
                    current = fields
                        .get(&plan.field)
                        .ok_or_else(|| unsupported(site))?
                        .clone();
                    delegate = Some(plan);
                    continue;
                }
                Calls::Leaf => false,
                Calls::MayReenter => true,
            };
            let height = match height {
                Some(h) => h,
                None if pending && reenter => {
                    self.attached.height(&current, role, base, label, site)?
                }
                None => 0,
            };
            break (body, reenter, height);
        };
        let mut local = Env::default();
        local.inherit(env);
        local.insert(body.receiver.clone(), current);
        if body.argument != "_" {
            local.insert(body.argument.clone(), key);
        }
        self.run_member(&body, &mut local, reenter.then_some(height), site, call_end)
    }

    pub(in super::super) fn call_unary(
        &mut self,
        env: &Env,
        value: Data,
        method: &str,
        site: &Node,
    ) -> Check<Data> {
        let (signature, _) = self
            .attached
            .signature(method)
            .ok_or_else(|| unsupported(site))?;
        let input = match &value {
            Data::Record(Some(owner), _) => {
                let layout = self
                    .attached
                    .layouts
                    .get(owner)
                    .ok_or_else(|| mismatch(site))?;
                ReceiverKey::Nominal(layout.id, owner.as_str().into())
            }
            _ => ReceiverKey::Scalar(value.upper_tag().ok_or_else(|| mismatch(site))?),
        };
        let instance = signature.unary_instance(&input).map_err(|err| {
            if let Some(member) = MemberSite::read(site) {
                signature.unary_error(&input, &member, err, site)
            } else {
                unsupported(site)
            }
        })?;
        let (_, id) = instance
            .methods
            .iter()
            .find(|(label, _)| label.name == method)
            .ok_or_else(|| unsupported(site))?;
        let body = self.attached.bodies[*id].clone();
        let reenter = matches!(self.check_method_body(&body)?, Calls::MayReenter);
        let mut local = Env::default();
        local.inherit(env);
        local.insert(body.receiver.clone(), value.represented());
        self.run_member(&body, &mut local, reenter.then_some(0), site, site)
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
    pub field: String,
    pub method: String,
    pub key_field: Option<String>,
    #[cfg(test)]
    pub premise: usize,
}

impl Catalog {
    pub(in super::super) fn delegate(&self, body: &Body, sites: &[Node]) -> Option<Calls> {
        if body.needs.is_empty() || body.wrapper.is_some() {
            return None;
        }
        let [site] = sites else {
            return None;
        };
        let ns = body.expr.children().collect::<Vec<_>>();
        let [recv, field, method, tail] = ns.as_slice() else {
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
        let (role, _) = self.signature(&method)?;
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
        if body.output != Output::Child(body.needs[j].group)
            && !matches!(body.output,Output::Direct(Column::Fixed(b)) if body.needs[j].upper==Some(b) && !matches!(b,Base::Float|Base::Rat))
        {
            return None;
        }
        Some(Calls::Delegate(Rc::new(Delegate {
            field,
            method,
            key_field,
            #[cfg(test)]
            premise: j,
        })))
    }
}
