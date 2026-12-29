//! §6.1–4. Collect prerequisites and verify members with the same expression
//! graph. A receiver parameter is universally quantified in this check.
//! The only permitted exit for an abstract value is its declared result.
use super::*;
use attached::{Body, Column, Output};

/// §6.1. The row of a method bounds the effects of its implementation.
/// A signature without a row declares a pure result.
pub(super) fn bounded(
    d: &Driver<'_>,
    g: &Graph,
    now: Id,
    allowed: &[Operation],
    expr: &Node,
) -> Check<()> {
    let declared = |op: &&Operation| {
        allowed
            .iter()
            .any(|x| (x.parent, x.op) == (op.parent, op.op))
    };
    match g.visible(now).iter().find(|op| !declared(op)) {
        Some(op) => Err(error(expr, d.undeclared(op))),
        None => Ok(()),
    }
}

/// The solver keeps the effect when no other bound of the body failed.
pub(super) fn inconsistent(d: &Driver<'_>, g: &Graph, expr: &Node) -> Diagnostic {
    match &g.undeclared {
        Some(op) => error(expr, d.undeclared(op)),
        None => mismatch(expr),
    }
}

// §6.2–3. A position may remain pending in an inferred function
// scheme. A method implementation has only the declared constraints.
// An arbitrary parameter cannot be assumed to have a tuple width.
pub(super) fn unresolved(g: &Graph) -> bool {
    g.selection_error.is_some() || !g.elements.is_empty() || !g.positions.is_empty()
}

mod defaults;

impl Driver<'_> {
    // §6.2. A Fold dictionary is valid for every accumulator, receiver
    // argument and callback. Check independently of concrete invocations.
    pub(in super::super::super) fn check_fold_body(
        &mut self,
        body: &attached::Traversal,
    ) -> Check<()> {
        self.traversal(body).map_err(|e| self.locate(&body.expr, e))
    }

    fn traversal(&mut self, body: &attached::Traversal) -> Check<()> {
        let expr = &body.expr;
        let mut g = Graph::with_casts(self, expr);
        let layout = &self.attached.layouts[&body.owner];
        let boundary = g.port();
        let mut args = Vec::new();
        let mut stored_rows = Vec::new();
        let mut columns = Product::new();
        for (i, &row) in layout.rows.iter().enumerate() {
            let value = if row {
                let effect = g.row();
                stored_rows.push(effect);
                data_fields::row_argument(&mut g, effect)
            } else {
                g.rigid(boundary)
            };
            args.push(value);
            columns.insert(Field::Index(i), g.nominal_slot(layout, i, value, true));
        }
        let tuple = g.port();
        g.product(tuple, columns, true);
        let receiver = g.variant(
            Head {
                owner: Nominal::projected(&body.owner, layout.id),
                name: body.owner.as_str().into(),
                layout: Some(layout.clone()),
            },
            tuple,
            true,
        );
        let acc = g.rigid(boundary);
        let item = g
            .fold_value(&body.item, &args, false)
            .ok_or_else(|| unsupported(expr))?;
        let first = g.row();
        let last = g.row();
        let next = g.arrow(item, acc, last);
        let step = g.arrow(acc, next, first);
        let now = g.row();
        let params = body
            .names
            .iter()
            .cloned()
            .zip([receiver, acc, step])
            .filter(|(k, _)| k != "_")
            .collect();
        let mut schedule = Schedule::default();
        let mut dots = Vec::new();
        let locals = HashMap::new();
        let mut source = Source {
            marker: None,
            d: self,
            position: body.position,
            params: &params,
            locals: &locals,
            g: &mut g,
            dots: &mut dots,
            in_arm: false,
            owner: 0,
            schedule: &mut schedule,
        };
        let Some(out) = source.expr(expr, now) else {
            return Err(schedule
                .invalid
                .or(schedule.missing)
                .unwrap_or_else(|| unsupported(expr)));
        };
        g.settle(out);
        g.flow(out, acc);
        if !stored_rows.is_empty() {
            // Reading an effectful field does not grant its row to fold.
            g.local_rows.push((stored_rows, now, out));
        }
        let solved = handler::resolve(self, &locals, &mut g, dots, &mut schedule);
        if let Some(e) = schedule.invalid.or(schedule.missing) {
            return Err(e);
        }
        if solved != Some(true) || unresolved(&g) {
            return Err(inconsistent(self, &g, expr));
        }
        bounded(self, &g, now, &[], expr)?;
        if self.selections.is_some() {
            members::implementation(self, &g, expr, receiver);
        }
        self.publish_plans(&mut g);
        Ok(())
    }

    // A call in another file can be the first to need this body.
    pub(in super::super::super) fn check_method_body(
        &mut self,
        body: &Body,
    ) -> Check<attached::Calls> {
        self.method_calls(body)
            .map_err(|e| self.locate(&body.expr, e))
    }

    fn method_calls(&mut self, body: &Body) -> Check<attached::Calls> {
        if let Some(calls) = body.checked.get() {
            return Ok(calls.clone());
        }
        if let Some(code) = self.attached.direct_text(self, body) {
            return Ok(attached::Calls::Text(code));
        }
        let (mut g, _, now, out) = self.method_graph(body, None)?;
        let expr = &body.expr;
        let nominal = |id| {
            g.declared_owner(out)
                .and_then(|name| self.attached.layouts.get(name))
                .is_some_and(|layout| layout.id == id)
        };
        let shape_ok = match body.output {
            Output::Receiver => match body.input {
                attached::Input::Nominal => g.declared_owner(out) == Some(body.owner.as_str()),
                attached::Input::List(_) => g.list_center(out).is_some(),
                _ => false,
            },
            Output::Nominal(id) => nominal(id),
            Output::Sequence(..) => g.list_center(out).is_some(),
            Output::Child(j) => match body.needs[j].upper {
                Some(attached::Upper::Nominal(id)) => nominal(id),
                _ => g.leaf(out),
            },
            _ => g.leaf(out),
        };
        if !shape_ok || unresolved(&g) || !g.covered(now, &body.projected) {
            return Err(inconsistent(self, &g, expr));
        }
        bounded(self, &g, now, &body.declared, expr)?;
        #[cfg(test)]
        if matches!(body.output, Output::Direct(Column::Parameter(_)))
            && let Some(report) = &g.local_report
        {
            let keys = |ops: &[Operation]| {
                ops.iter()
                    .map(|o| format!("⟨{},{}⟩", o.parent, o.op))
                    .collect::<Vec<_>>()
                    .join(",")
            };
            let sent = keys(g.visible(now));
            let allowed = keys(&body.declared);
            self.method_reports
                .push(format!("⟨{report},{out},[{sent}],[{allowed}]⟩").into_boxed_str());
        }
        let calls = self
            .attached
            .delegate(self, body, &g.keyed_sites)
            .unwrap_or_else(|| g.method_calls());
        self.publish_plans(&mut g);
        let _ = body.checked.set(calls.clone());
        Ok(calls)
    }

    pub(in super::super::super) fn method_premises(
        &self,
        body: &Body,
        helpers: &Preview,
        dependencies: &mut Vec<attached::Dependency>,
    ) -> Check<Vec<attached::Need>> {
        let (g, params, _, _) = self.method_graph(body, Some(helpers))?;
        g.inferred_premises(&params, body, dependencies)
    }

    fn method_graph(
        &self,
        body: &Body,
        helpers: Option<&Preview>,
    ) -> Check<(Graph, Vec<Id>, Id, Id)> {
        let mut g = Graph::with_casts(self, &body.expr);
        if helpers.is_some() {
            g.probe_premises();
        }
        let mut schedule = Schedule {
            preview: helpers.cloned(),
            ..Schedule::default()
        };
        let mut dots = Vec::new();
        let locals = HashMap::new();
        let now = g.row();
        let (parameters, children, receiver) = match body.input {
            attached::Input::Receiver(base) | attached::Input::ScalarKey(base, _) => {
                (Vec::new(), Vec::new(), g.literal(Bound::scalar(base)))
            }
            attached::Input::List(element) => {
                let center = products::element(self, &mut g, element)
                    .ok_or_else(|| unsupported(&body.expr))?;
                // An impl for a fixed list element must not admit a
                // wider element via another occurrence of the receiver.
                if let attached::Upper::Scalar(b) = element {
                    g.require(center, Bound::scalar(b));
                }
                (Vec::new(), Vec::new(), g.list(center, true))
            }
            attached::Input::Record(ref keys) => {
                let receiver = g.port();
                let boundary = g.port();
                let parameters: Vec<_> = keys.iter().map(|_| g.rigid(boundary)).collect();
                let fields = keys
                    .iter()
                    .cloned()
                    .map(Field::Name)
                    .zip(parameters.iter().copied())
                    .collect();
                g.product(receiver, fields, true);
                (parameters, Vec::new(), receiver)
            }
            attached::Input::Nominal | attached::Input::Key(_) => {
                let layout = &self.attached.layouts[&body.owner];
                // Each type parameter can occur in several fields. Its output
                // obligation below is a flow *into* the same rigid port. No
                // method-local type is exported through a generalized scheme.
                let boundary = g.port();
                let parameters: Vec<_> = (0..layout.arity).map(|_| g.rigid(boundary)).collect();
                let children = g
                    .assume(&parameters, body, boundary)
                    .ok_or_else(|| unsupported(&body.expr))?;
                let tuple = g.port();
                let slots = parameters
                    .iter()
                    .enumerate()
                    .map(|(i, &v)| (Field::Index(i), g.nominal_slot(layout, i, v, true)))
                    .collect();
                g.product(tuple, slots, true);
                let receiver = g.variant(
                    Head {
                        owner: Nominal::Projected(layout.id),
                        name: body.owner.as_str().into(),
                        layout: Some(layout.clone()),
                    },
                    tuple,
                    true,
                );
                (parameters, children, receiver)
            }
        };
        let mut params = HashMap::from([(body.receiver.clone(), receiver)]);
        if let Some(right) = &body.second {
            for name in [&body.argument, right] {
                if name == "_" {
                    continue;
                }
                let value = match body.output {
                    Output::Direct(Column::Fixed(b)) => g.literal(Bound::scalar(b)),
                    Output::Nominal(id) => g
                        .nominal_output(id, true)
                        .ok_or_else(|| unsupported(&body.expr))?,
                    _ => return Err(unsupported(&body.expr)),
                };
                params.insert(name.clone(), value);
            }
        }
        if body.receiver_input && body.argument != "_" {
            params.insert(body.argument.clone(), receiver);
        }
        if let Some(argument) = &body.ordinary
            && body.argument != "_"
        {
            let value = products::method_argument(&mut g, argument, true)
                .ok_or_else(|| unsupported(&body.expr))?;
            params.insert(body.argument.clone(), value);
        }
        if let attached::Input::Key(key) | attached::Input::ScalarKey(_, key) = body.input
            && body.argument != "_"
        {
            let key = match key {
                attached::InputKey::Fixed(base) => g.literal(Bound::scalar(base)),
                attached::InputKey::Nominal(id) => products::nominal(self, &mut g, id, true)
                    .ok_or_else(|| unsupported(&body.expr))?,
                attached::InputKey::ListField(id, element) => {
                    let (name, layout) = self
                        .attached
                        .layout_by_id(id)
                        .ok_or_else(|| unsupported(&body.expr))?;
                    let inner = products::element(self, &mut g, element)
                        .ok_or_else(|| unsupported(&body.expr))?;
                    g.list_field_key(name, layout, inner)
                }
                attached::InputKey::Unary | attached::InputKey::Rigid(_) => {
                    return Err(unsupported(&body.expr));
                }
            };
            let argument = if let Some(cmd) = &body.wrapper {
                let output = if cmd.arity == 1 {
                    None
                } else {
                    Some(match body.output {
                        Output::Receiver => receiver,
                        Output::Direct(Column::Parameter(i)) => parameters[i],
                        Output::Direct(Column::Fixed(b)) => g.literal(Bound::scalar(b)),
                        Output::Child(j) => children[j],
                        Output::Sequence(kind, base) => g.sequence_output(kind, base, true),
                        Output::Nominal(id) => g
                            .nominal_output(id, true)
                            .ok_or_else(|| unsupported(&body.expr))?,
                    })
                };
                g.wrapped_key(&self.attached, cmd, key, output, true)
                    .ok_or_else(|| unsupported(&body.expr))?
            } else {
                key
            };
            params.insert(body.argument.clone(), argument);
        }
        let mut source = Source {
            marker: None,
            d: self,
            position: None,
            params: &params,
            locals: &locals,
            g: &mut g,
            dots: &mut dots,
            in_arm: false,
            owner: 0,
            schedule: &mut schedule,
        };
        let expr = &body.expr;
        let Some(out) = source.expr(expr, now) else {
            return Err(schedule
                .invalid
                .or(schedule.missing)
                .unwrap_or_else(|| unsupported(expr)));
        };
        g.settle(out);
        match body.output {
            Output::Receiver => g.flow(out, receiver),
            Output::Direct(Column::Parameter(i)) => g.flow(out, parameters[i]),
            Output::Direct(Column::Fixed(base)) => g.require(out, Bound::scalar(base)),
            Output::Child(j) => g.flow(out, children[j]),
            Output::Sequence(kind, base) => {
                let expected = g.sequence_output(kind, base, false);
                g.flow(out, expected);
            }
            Output::Nominal(id) => {
                let target = g
                    .nominal_output(id, false)
                    .ok_or_else(|| unsupported(expr))?;
                g.flow(out, target);
            }
        }
        let solved = handler::resolve(self, &locals, &mut g, dots, &mut schedule);
        if let Some(e) = schedule.invalid.or(schedule.missing) {
            return Err(e);
        }
        match solved {
            None => return Err(unsupported(expr)),
            Some(false) => return Err(inconsistent(self, &g, expr)),
            Some(true) => (),
        }
        if helpers.is_none() && self.selections.is_some() {
            members::implementation(self, &g, expr, receiver);
        }
        Ok((g, parameters, now, out))
    }
}
