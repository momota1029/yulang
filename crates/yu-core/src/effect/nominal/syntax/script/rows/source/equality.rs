//! Infer the where-clause from the same body for explicit and derived Eq.
use super::*;

impl Driver<'_> {
    pub(in super::super::super) fn equality_premises(
        &mut self,
        owner: &str,
        body: &attached::EqualityBody,
    ) -> Check<Vec<usize>> {
        let shape = self.shapes[owner].clone();
        let layout = self.attached.layouts[owner].clone();
        let mut g = Graph::with_casts(self);
        let variables: Vec<_> = (0..layout.arity).map(|_| g.port()).collect();
        let mut fields = Product::new();
        for (name, ty) in &shape.ordered {
            let id = if let Some(ty) = ty {
                if layout
                    .equality_fields()
                    .is_some_and(|fs| !fs.contains(name))
                {
                    continue;
                }
                let id = g.port();
                annotate_value(self, &mut g, id, ty, true).ok_or_else(|| unsupported(ty))?;
                id
            } else {
                variables[shape.parameter_index(name)?]
            };
            fields.insert(Field::Name(name.clone()), id);
        }
        let record = g.port();
        g.product(record, fields, true);
        self.eq_body(body, g, record, variables).map_err(|err| {
            // Only refine a failed body diagnostic. Successful derivation
            // needs exactly the same solve as a written implementation.
            let Some(range) = layout
                .equality_via_range()
                .or_else(|| layout.equality_range())
            else {
                return err;
            };
            for (field, ty) in &shape.ordered {
                let Some(ty) = ty else {
                    continue;
                };
                if layout
                    .equality_fields()
                    .is_some_and(|fs| !fs.contains(field))
                {
                    continue;
                }
                let mut probe = Graph::default();
                probe.list_eq = self
                    .attached
                    .list_eq
                    .iter()
                    .map(|(base, _)| *base)
                    .collect();
                let id = probe.port();
                if annotate_value(self, &mut probe, id, ty, true).is_none() {
                    continue;
                }
                probe.arithmetic(id, id, Infix::Eq, 0);
                if probe.solve() == Some(false) || !probe.operators.is_empty() {
                    return self.locate(
                        ty,
                        Diagnostic {
                            source: None,
                            range,
                            cause: Cause::UnsatisfiedDerive {
                                role: "Eq".into(),
                                owner: owner.into(),
                                field: field.clone(),
                            },
                            constructor: None,
                            shape: None,
                            origins: None,
                        },
                    );
                }
            }
            err
        })
    }

    pub(in super::super::super) fn list_equality_body(
        &mut self,
        element: Base,
        body: &attached::EqualityBody,
    ) -> Check<()> {
        let mut g = Graph::with_casts(self);
        let id = g.port();
        g.pin_list(id, Bound::scalar(element), true);
        if !self.eq_body(body, g, id, vec![])?.is_empty() {
            return Err(mismatch(&body.expr));
        }
        Ok(())
    }

    fn eq_body(
        &mut self,
        body: &attached::EqualityBody,
        mut g: Graph,
        record: Id,
        variables: Vec<Id>,
    ) -> Check<Vec<usize>> {
        let now = g.row();
        let params = HashMap::from([(body.left.clone(), record), (body.right.clone(), record)]);
        let mut schedule = Schedule::default();
        let locals = HashMap::new();
        let mut dots = Vec::new();
        let expr = &body.expr;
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
        let Some(out) = source.expr(expr, now) else {
            return Err(schedule
                .invalid
                .or(schedule.missing)
                .unwrap_or_else(|| unsupported(expr)));
        };
        g.require(out, Bound::scalar(Base::Bool));
        let input = g.port();
        g.product(
            input,
            variables
                .iter()
                .enumerate()
                .map(|(i, v)| (Field::Index(i), *v))
                .collect(),
            false,
        );
        let root = g.arrow(input, out, now);
        g.members.push(root);
        let solved = handler::resolve(self, &locals, &mut g, dots, &mut schedule);
        if let Some(err) = schedule.invalid.or(schedule.missing) {
            return Err(err);
        }
        if solved != Some(true)
            || !g.visible(now).is_empty()
            || !g.leaf(out)
            || g.selection_error.is_some()
            || variables.iter().any(|&v| !g.unconstrained(v))
        {
            return Err(mismatch(expr));
        }
        let scheme = g.generalize(root).ok_or_else(|| unsupported(expr))?;
        let mut needs = body.declared.clone();
        if !scheme.elements.is_empty() || !scheme.displays.is_empty() {
            return Err(unsupported(expr));
        }
        for requirement in scheme.arithmetic {
            if requirement.op != Arithmetic::Eq
                || requirement.lower != Bound::NEVER
                || !requirement.structures.is_empty()
            {
                return Err(mismatch(expr));
            }
            let [input] = requirement.inputs.as_slice() else {
                return Err(mismatch(expr));
            };
            let pos = variables
                .iter()
                .position(|id| id == input)
                .ok_or_else(|| mismatch(expr))?;
            needs.push(pos);
        }
        needs.sort_unstable();
        needs.dedup();
        self.publish_plans(&mut g);
        Ok(needs)
    }
}
