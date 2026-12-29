//! ProducerStages.order. A returned function can finish a strict
//! prefix by producing another closure. Compile this step as a call
//! when the next stage can itself reach the producer through a saved
//! environment. Never run those prefix steps while taking arguments.
use super::*;
#[cfg(test)]
mod replay;
use crate::recursive::branch::handlers::Call;

pub(in super::super::super) struct Stage {
    producer: usize,
    first: usize,
    owner: usize,
    unit: bool,
    pub(super) product: Option<Box<Data>>,
    active: Vec<usize>,
    visibility: Visibility,
    sends: Vec<Occurrence>,
    #[cfg(test)]
    stop: usize,
}

impl Effects {
    // The table of results is allocated strictly after its producer,
    // so walking to a producer always decreases the table index.
    pub(super) fn producer(&self, root: usize) -> Option<(usize, Rc<Stage>)> {
        if self.stages.is_empty() {
            return None;
        }
        for frame in self.tails.iter().rev() {
            let Target::Returned {
                root: mut family, ..
            } = frame.target
            else {
                continue;
            };
            while let Some(stage) = self.stages.get(&family) {
                debug_assert!(stage.producer < family);
                if stage.producer == root {
                    return Some((family, stage.clone()));
                }
                family = stage.producer;
            }
        }
        None
    }

    // An open recursive return belongs to end_loop. A local transfer
    // or condition also has to stay in its original frame.
    pub(super) fn can_stage(&self, result: usize, stop: usize) -> bool {
        let frame = self.tails.last().unwrap();
        frame.returns.is_empty()
            && frame.transferable
            && frame.active == self.active
            && result >= stop
            && self.origin(result) == result
            && !self.returns.contains(result)
            && !self.returns.linked(result)
            && self
                .closures
                .get(&result)
                .is_some_and(|arms| !arms.is_empty())
    }
}

impl Driver<'_> {
    pub(super) fn finish_stage(&mut self, result: usize, stop: usize, site: &Node) -> Check<Data> {
        let frame = self.effects.tails.pop().unwrap();
        let Target::Returned {
            root,
            unit,
            product,
        } = frame.target
        else {
            unreachable!()
        };
        let first = frame.first;
        let owner = frame.entry - 1;
        debug_assert!(root < first && first < stop && stop <= result);
        self.close_procedure(owner, first, result);
        // The producer's steps now form a procedure. Its callers see
        // the requests at the Invoke, with the internal order preserved.
        let mut sends = self.effects.sends.split_off(frame.start);
        if !sends.is_empty() {
            let region = graph::Graph::build(owner, &self.steps, &self.effects.routes);
            graph::Origin::publish(Rc::new(region), &mut sends);
        }
        let stage = Rc::new(Stage {
            sends,
            producer: root,
            first,
            owner,
            unit,
            product,
            active: frame.active,
            visibility: frame.initial.visible,
            #[cfg(test)]
            stop,
        });
        // The first call also reads its private arguments before the VM
        // clears the window. Further calls may use different sources.
        let args = (first..stop).map(|i| (i, i)).collect();
        let dest = stage.call(self, result, args, site)?;
        self.link_returns(result, self.effects.closures[&result].clone());
        if let Some(products::Return::Function { signature, .. }) = frame.product_result {
            self.effects.returns.residual(result, signature);
        }
        self.effects.stages.insert(result, stage);
        Ok(dest)
    }
}

impl Stage {
    pub(super) fn apply(
        &self,
        d: &mut Driver<'_>,
        family: usize,
        from: usize,
        local: &Env,
        arg: Data,
        site: &Node,
    ) -> Check<Data> {
        let unit = matches!(&arg, Data::Tuple(t) if t.is_empty());
        if self.unit != unit
            || self.active != d.effects.active
            || local.condition.is_some()
            || !d.effects.same_visibility(&self.visibility, &local.visible)
        {
            return Err(unsupported(site));
        }
        for q in &self.sends {
            let parent = d.effects.catalog.ops[q.operation].mark.parent;
            if self.visibility.protection(parent) != local.visible.protection(parent)
                || self.visibility.installations(parent) != local.visible.installations(parent)
            {
                return Err(unsupported(site));
            }
        }
        let mut args = vec![(self.first, from)];
        if let Some(initial) = self.product.as_deref() {
            let mut values = Vec::new();
            if !products::collect(initial, &arg, local, &d.effects, &mut values) {
                return Err(unsupported(site));
            }
            values.sort_unstable_by_key(|(_, to)| *to);
            for (value, to) in values {
                let src = match value {
                    Data::Closure(i) => i,
                    other => d.stage_argument(other, to, site)?,
                };
                args.push((to, src));
            }
        } else if !unit {
            let other = d.stage_argument(arg, self.first + 1, site)?;
            args.push((self.first + 1, other));
        }
        if let Some(c) = &mut d.cps {
            c.returned(site);
        }
        self.call(d, family, args, site)
    }

    fn call(
        &self,
        d: &mut Driver<'_>,
        family: usize,
        args: Vec<(usize, usize)>,
        site: &Node,
    ) -> Check<Data> {
        let dest = d.copy_closure(family, site)?;
        let call = Call {
            owner: self.owner,
            args,
            dest,
            between: Vec::new(),
            hidden: Arc::from([]),
            protection: Vec::new(),
        };
        #[cfg(test)]
        replay::observe(self, d, family, &call);
        if !self.sends.is_empty() {
            let pc = d.steps.len();
            let caller = site.ancestors().last();
            d.effects.sends.extend(self.sends.iter().map(|event| {
                let mut q = event.clone();
                q.pc = pc;
                q.locate_at_call(caller.as_ref(), site);
                q
            }));
        }
        d.emit_control(Control::Invoke(call));
        Ok(Data::Closure(dest))
    }
}
