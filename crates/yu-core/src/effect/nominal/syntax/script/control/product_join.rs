//! Project a sequence of alternatives onto the fields of a plain
//! product (Joins.lean). Emit the original tests and bodies in order.
//! Only the private selections at the exits can be combined.
use super::*;

type Arm = (usize, usize, Data);

struct Nested {
    site: Node,
    chain: Node,
    arms: Arms<Arm>,
}

impl Driver<'_> {
    pub(super) fn emit_if_arms(
        &mut self,
        env: &mut Env,
        site: &Node,
    ) -> Check<(Arms<Arm>, Option<Node>, bool)> {
        let mut products = true;
        let (arms, fallback) = self.conditional_arms(site, |d, condition, body| {
            let bit = d.condition_expr(env, condition)?;
            let arm = d.begin_choice(bit, site, |d| d.expr(env, body))?;
            products &= matches!(arm.2, Data::Record(Some(_), _) | Data::Tuple(_));
            Ok(arm)
        })?;
        Ok((arms, fallback, products))
    }

    // Unlike elsif, else if has its own expression sites. A bare
    // operand without a cast has no finalization work for a product:
    // neither constructor_payload, plan_empty nor scalar recovery
    // applies. Keep ordinary traversal when recording CPS facts.
    fn nested_if(&self, chain: &Node) -> Option<Node> {
        if self.cps.is_some() || chain.kind() != K::OperatorChain {
            return None;
        }
        let inner = single(chain).ok()?;
        (inner.kind() == K::IfExpression
            && inner.last_child()?.kind() == K::ElseArm
            && !self.decisions.construction_casts.contains_key(chain)
            && !self.decisions.construction_casts.contains_key(&inner))
        .then_some(inner)
    }

    pub(super) fn product_chain(
        &mut self,
        env: &mut Env,
        site: &Node,
        first: Arms<Arm>,
        mut other: Node,
    ) -> Check<Data> {
        let mut nested = Vec::new();
        let mut count = first.size_hint().0;
        while count < 64
            && let Some(inner) = self.nested_if(&other)
        {
            let (arms, fallback, products) = self.emit_if_arms(env, &inner)?;
            let next = fallback.ok_or_else(|| unsupported(&inner))?;
            count += arms.size_hint().0;
            nested.push(Nested {
                site: inner,
                chain: other,
                arms,
            });
            other = next;
            if !products {
                break;
            }
        }
        let mut value = self.expr(env, &other)?;
        // A terminal abort has no value to select. Let the ordinary
        // join resolve that innermost conditional first.
        if matches!(value, Data::Never(_))
            && let Some(last) = nested.pop()
        {
            count -= last.arms.size_hint().0;
            value = self.join_nested(env, last, value)?;
        }
        if (2..=64).contains(&count)
            && matches!(value, Data::Record(Some(_), _) | Data::Tuple(_))
            && let Some(result) = self.select_product(
                first
                    .clone()
                    .chain(nested.iter().flat_map(|level| level.arms.clone()))
                    .collect(),
                &value,
            )
        {
            return Ok(result);
        }
        // Preserve each original join site for casts, choices and errors.
        for level in nested.into_iter().rev() {
            value = self.join_nested(env, level, value)?;
        }
        self.join_conditional(site, first, None, value)
    }

    fn join_nested(&mut self, env: &mut Env, level: Nested, value: Data) -> Check<Data> {
        let value = self.join_conditional(&level.site, level.arms, None, value)?;
        self.finish_nested_if(env, &level.site, &level.chain, value)
    }

    fn select_product(&mut self, arms: Vec<Arm>, fallback: &Data) -> Option<Data> {
        let mut tests = Vec::with_capacity(arms.len());
        let mut values = Vec::with_capacity(arms.len() + 1);
        for (branch, _, value) in &arms {
            let Step::Unless { test, .. } = self.steps[*branch] else {
                return None;
            };
            tests.push(test);
            values.push(value);
        }
        values.push(fallback);
        let mut plan = Plan {
            driver: self,
            tests: &tests,
            outputs: Vec::new(),
            remaining: 128,
        };
        let result = plan.product(&values, 0)?;
        if plan.outputs.len() < 4 {
            return None;
        }
        // Nothing has been installed yet. Every taken arm jumps to the
        // same selection, which reads guards only up to the first hit.
        let outputs = plan.outputs;
        for (_, skip, _) in arms {
            self.patch(skip);
        }
        for expr in outputs {
            self.push(expr, Event::Private);
        }
        Some(result)
    }
}

struct Plan<'a, 'd> {
    driver: &'a Driver<'d>,
    tests: &'a [usize],
    outputs: Vec<Expr>,
    remaining: usize,
}

impl Plan<'_, '_> {
    fn product(&mut self, values: &[&Data], depth: usize) -> Option<Data> {
        // Shared subtrees can have exponentially many paths. Bound both
        // the speculative expansion and recursion before falling back.
        if depth > 8 || self.remaining == 0 {
            return None;
        }
        self.remaining -= 1;
        match values[0] {
            Data::Tuple(items) => {
                let n = items.len();
                if n == 0 || n > self.remaining {
                    return None;
                }
                let mut out = Vec::with_capacity(n);
                for i in 0..n {
                    let children = values
                        .iter()
                        .map(|v| match v {
                            Data::Tuple(xs) if xs.len() == n => Some(&xs[i]),
                            _ => None,
                        })
                        .collect::<Option<Vec<_>>>()?;
                    out.push(self.product(&children, depth + 1)?);
                }
                Some(Data::Tuple(out.into()))
            }
            Data::Record(Some(owner), first)
                if owner != references::OWNER
                    && self.driver.tree_record_id(values[0]).is_none() =>
            {
                let shape = self.driver.shapes.get(owner)?;
                let n = shape.ordered.len();
                if n == 0 || n > self.remaining {
                    return None;
                }
                let fields = values
                    .iter()
                    .map(|v| match v {
                        Data::Record(Some(name), xs) if name == owner && xs.len() == n => Some(xs),
                        _ => None,
                    })
                    .collect::<Option<Vec<_>>>()?;
                if fields.iter().all(|xs| Rc::ptr_eq(first, xs)) {
                    return Some(values[0].clone());
                }
                let mut out = Fields::with_capacity(n);
                for (name, _) in &shape.ordered {
                    let children = fields
                        .iter()
                        .map(|xs| xs.get(name))
                        .collect::<Option<Vec<_>>>()?;
                    out.insert(name.clone(), self.product(&children, depth + 1)?);
                }
                Some(Data::Record(Some(owner.clone()), Rc::new(out)))
            }
            Data::Scalar(..) | Data::Inferred(..) => {
                let (&last, arms) = values.split_last()?;
                let mut tag = last.scalar_tag();
                let mut rows = Vec::with_capacity(arms.len());
                for (&test, value) in self.tests.iter().zip(arms).rev() {
                    tag = value.scalar_tag().join(tag);
                    rows.push((Expr::Read(test + 1), leaf(value)?));
                }
                rows.reverse();
                self.outputs.push(Expr::Select(rows, Box::new(leaf(last)?)));
                Some(tag.data(Expr::Read(self.driver.cells.len() + self.outputs.len())))
            }
            _ => None,
        }
    }
}

fn leaf(data: &Data) -> Option<Expr> {
    match data {
        Data::Scalar(_, e) | Data::Inferred(e, _)
            if matches!(e, Expr::Read(_) | Expr::Literal(_)) =>
        {
            Some(e.clone())
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests;
