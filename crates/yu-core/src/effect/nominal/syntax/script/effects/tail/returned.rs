//! ScriptEscape.CapturedCall. A returned lambda may call a function
//! saved by an earlier installation. Its environment is data, so one
//! dispatch site works for every depth of the captured chain.
use super::*;
mod stages;
pub(in super::super) use stages::Stage;

impl Driver<'_> {
    // Returning to an earlier iteration would jump out of a recursive
    // procedure. Defer this check until all alternatives have been
    // compiled: the transfer and the recursion can be in different arms.
    pub(in super::super::super) fn note_loop_transfer(&mut self, restart: usize) {
        for frame in self.effects.tails.iter_mut().rev() {
            if frame.entry <= restart {
                break;
            }
            if matches!(frame.target, Target::Returned { .. }) {
                frame.transferable = false;
            }
        }
    }

    pub(in super::super) fn call_returned(
        &mut self,
        from: usize,
        scope: apply::CallScope<'_>,
        arg: Data,
        site: &Node,
    ) -> Check<Data> {
        self.supply_returned(from, scope, Vec::new(), arg, site)
    }

    pub(in super::super::super) fn supply_returned(
        &mut self,
        from: usize,
        scope: apply::CallScope<'_>,
        mut prefix: Vec<Data>,
        arg: Data,
        site: &Node,
    ) -> Check<Data> {
        let root = self.effects.origin(from);
        let linked = self.effects.returns.linked(root);
        let arity = self.effects.returns.arity(root);
        let arg = if arity > 1 {
            prefix.push(arg);
            if prefix.len() < arity {
                return Ok(Data::ReturnedArgs(from, Rc::new(prefix)));
            }
            Data::Tuple(prefix.into())
        } else {
            arg
        };
        let unit = matches!(&arg, Data::Tuple(t) if t.is_empty());
        let product = !unit
            && (self.effects.fresh.contains_key(&root) || linked)
            && matches!(
                arg,
                Data::Tuple(_) | Data::Record(..) | Data::Columns(_) | Data::Symbol(..)
            );
        if !unit
            && !product
            && !matches!(
                arg,
                Data::Scalar(..) | Data::Inferred(..) | Data::Sequence(_) | Data::Pending(_)
            )
        {
            // A freshly recursive recipe needs a finite argument layout
            // before opening its own saved callback. Inline dispatch here
            // would compile the same alternative again without a frame.
            if self.effects.fresh.contains_key(&root) {
                return Err(unsupported(site));
            }
            return self.dispatch(from, site, |d, v| d.supply_in(scope, v, arg.clone(), site));
        }
        // Once the strict argument is evaluated, different call sites
        // can use the same table. Never expand all paths through them.
        if let Some(index) = self.effects.tails.iter().rposition(
            |frame| matches!(frame.target, Target::Returned { root: r, .. } if r == root),
        ) {
            let frame = &self.effects.tails[index];
            if !matches!(frame.target, Target::Returned {unit: u, ..} if u == unit) {
                return Err(mismatch(site));
            }
            if !self
                .effects
                .same_visibility(&frame.initial.visible, &scope.body.visible)
                || frame.active != self.effects.active
            {
                return Err(unsupported(site));
            }
            let first = frame.first;
            let mut params = Vec::with_capacity(2);
            params.push((Data::Closure(from), first));
            if let Target::Returned {
                product: Some(initial),
                ..
            } = &frame.target
            {
                if !products::collect(initial, &arg, scope.body, &self.effects, &mut params) {
                    return Err(unsupported(site));
                }
                params.sort_unstable_by_key(|(_, to)| *to);
            } else if !unit {
                if product {
                    return Err(mismatch(site));
                }
                params.push((arg, first + 1));
            }
            if let Some(c) = &mut self.cps {
                c.returned(site);
            }
            // A saved loop target can outlive the loop. An actual
            // transfer checks its lifetime and marks crossing frames.
            let local = scope.body;
            return self.invoke_recursive(index, local, params, site, local.condition.is_none());
        }

        if linked && let Some((family, stage)) = self.effects.producer(root) {
            if stage.product.is_some() != product {
                return Err(mismatch(site));
            }
            return stage.apply(self, family, from, scope.body, arg, site);
        }
        if let Some(c) = &mut self.cps {
            c.dispatch(site);
        }
        let first = self.copy_closure(from, site)?;
        self.steps.push(Step::Set { to: first, from });
        // Both operands have private positions. Re-entry reads both
        // sources from the frozen caller, even if the slots overlap.
        let arg = if product {
            let mut value = arg;
            let mut remaining = PRODUCT_LIMIT;
            if !self.prepare_product(&mut value, &mut remaining, 0, false) {
                return Err(unsupported(site));
            }
            value
        } else {
            match arg {
                Data::Scalar(_, e) | Data::Inferred(e, _) => self.inferred(e),
                _ => self.snapshot(&arg, site)?,
            }
        };
        let parameters_end = self.cells.len();
        let mut product_result = None;
        if let Some(mut signature) = self.effects.returns.signature(root, arity) {
            if signature.inputs > arity {
                signature.inputs -= arity;
                let seed = self.opaque(crate::recursive::branch::handlers::Kind::Closure);
                self.effects.closures.insert(seed, Rc::new([]));
                product_result = Some(products::Return::Function { seed, signature });
            } else {
                let args = match &arg {
                    Data::Tuple(items) if arity > 1 => items.as_ref(),
                    _ => std::slice::from_ref(&arg),
                };
                if let Some(staging) = signature.result_slots(self, args, site)? {
                    let recipe = Rc::from([self.recipe(staging.clone(), site)?]);
                    product_result = Some(products::Return::Product {
                        recipe,
                        staging,
                        packet: true,
                    });
                }
            }
        }
        let mut local = scope.body.clone();
        let entry = self.steps.len() + 1;
        local.visible.push(entry - 1);
        self.steps.push(Step::Jump(entry));
        self.effects.tails.push(Loop {
            target: Target::Returned {
                root,
                unit,
                product: product.then(|| Box::new(arg.clone())),
            },
            first,
            entry,
            start: self.effects.sends.len(),
            returns: Vec::new(),
            product_result,
            depth: self.depth,
            active: self.effects.active.clone(),
            initial: Env {
                visible: local.visible.clone(),
                ..Env::default()
            },
            transferable: true,
            table: None,
            params: Vec::new(),
            routed_callbacks: Vec::new(),
            fresh_callback: None,
            products: Vec::new(),
        });
        let inner = apply::CallScope {
            body: &local,
            ..scope
        };
        let result = self.dispatch(first, site, |d, mut v| {
            if arity == 1 {
                return d.supply_in(inner, v, arg.clone(), site);
            }
            let Data::Tuple(args) = &arg else {
                return Err(unsupported(site));
            };
            for x in args.iter() {
                v = d.supply_in(inner, v, x.clone(), site)?;
            }
            Ok(v)
        });
        let frame = self.effects.tails.last().unwrap();
        let result = result.and_then(|out| {
            if !frame.transferable && !frame.returns.is_empty() {
                return Err(unsupported(site));
            }
            Ok(out)
        });
        if let Ok(Data::Closure(slot)) = &result
            && linked
            && scope.body.condition.is_none()
            && self.effects.can_stage(*slot, parameters_end)
        {
            return self.finish_stage(*slot, parameters_end, site);
        }
        self.end_loop(result, site)
    }
}
