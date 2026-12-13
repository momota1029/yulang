//! A non-tail recursive use needs a fresh local window. The initial
//! invocation enters an empty delimiter. Later invocations return
//! through transparent frames, including when resumed by an outer arm.
use super::*;
use crate::{effect::nominal::syntax::script::lists, recursive::branch::handlers::Call};

pub(super) struct Use {
    dest: usize,
    pc: usize,
    nested: bool,
}

impl Driver<'_> {
    pub(super) fn invoke_recursive(
        &mut self,
        index: usize,
        local: &Env,
        params: Vec<(Data, usize)>,
        site: &Node,
    ) -> Check<Data> {
        let frame = &self.effects.tails[index];
        if !self.effects.active.starts_with(&frame.active)
            || !local.exits.is_empty()
            || local.condition.is_some()
            || local.loop_label.is_some()
        {
            return Err(unsupported(site));
        }
        // The body must see each intervening handler. A callback
        // may hide it using the permission recorded at entry.
        for (i, id) in self.effects.active.iter().enumerate() {
            for &parent in &self.effects.parents[id] {
                let visible = local.visible.admits(*id, parent);
                if i < frame.active.len() {
                    if visible != frame.initial.visible.admits(*id, parent) {
                        return Err(unsupported(site));
                    }
                } else if !visible {
                    return Err(unsupported(site));
                }
            }
        }
        let owner = frame.entry - 1;
        let between = self.effects.active[frame.active.len()..].to_vec();
        let nested = !between.is_empty();
        let mut args = Vec::with_capacity(params.len());
        for (arg, to) in params {
            let from = match arg {
                Data::Closure(i) => i,
                other => {
                    let (_, expr) = other.scalar(site)?;
                    let i = self.cells.len();
                    self.push(expr, Event::Private);
                    self.weak.ties.push((to, i));
                    i
                }
            };
            args.push((to, from));
        }

        let pc = self.steps.len();
        // An intervening delimiter needs an upper bound before we
        // finish compiling this body. Validate it at the final join.
        if nested {
            for (operation, sig) in self.effects.catalog.ops.iter().enumerate() {
                if self.effects.tails[index]
                    .active
                    .iter()
                    .any(|id| self.effects.parents[id].contains(&sig.mark.parent))
                {
                    self.effects.sends.push(Occurrence {
                        operation,
                        pc,
                        repeats: true,
                        hidden: Arc::from([]),
                        site: site.clone(),
                    });
                }
            }
        }
        let dest = self.transfer_cell(lists::center(&[]));
        self.effects.tails[index]
            .returns
            .push(Use { dest, pc, nested });
        self.emit_control(Control::Invoke(Call {
            owner,
            args,
            dest,
            between,
        }));
        Ok(Port::Scalar(dest).data(None))
    }

    pub(super) fn finish_recursive(
        &mut self,
        frame: Loop,
        result: Data,
        site: &Node,
    ) -> Check<Data> {
        self.recursive_requests(&frame, site)?;
        let Port::Scalar(value) = self.port(result, site)? else {
            return Err(unsupported(site));
        };
        self.weak
            .ties
            .extend(frame.returns.into_iter().map(|call| (value, call.dest)));
        let owner = frame.entry - 1;
        self.emit_control(Control::Yield(owner));
        self.emit_control(Control::Finish {
            owner,
            result: Some(value),
        });
        let limit = self.cells.len();
        let code = Code {
            snapshot: true,
            first: frame.first,
            body_end: limit,
            limit,
            extent: limit,
            value: Some(value),
            out: Some(value),
            after: self.steps.len(),
            clauses: Vec::new(),
        };
        self.steps[owner] = Step::Handler(Box::new(Control::Enter(code)));
        Ok(Port::Scalar(value).data(None))
    }

    fn recursive_requests(&mut self, frame: &Loop, site: &Node) -> Check<()> {
        let sends = &self.effects.sends[frame.start..];
        if sends.is_empty() {
            return Ok(());
        }
        let nested = frame.returns.iter().any(|call| call.nested);
        let mut row = std::collections::BTreeSet::new();
        for q in sends {
            let sig = &self.effects.catalog.ops[q.operation];
            if nested
                && (!q.hidden.is_empty()
                    || !frame
                        .active
                        .iter()
                        .any(|id| self.effects.parents[id].contains(&sig.mark.parent)))
            {
                return Err(error(&q.site, Cause::Unhandled(sig.mark.clone())));
            }
            row.insert((q.operation, q.hidden.clone()));
        }
        // With the original delimiters we can wait for the actual
        // row and rule out a second request by local reachability.
        let repeats = nested
            || graph::Graph::multiple(
                frame.entry - 1,
                &self.steps,
                &self.effects.routes,
                sends,
                frame.returns.iter().map(|c| c.pc),
            );
        // A callback inside another callback can bypass the new
        // handlers altogether. Include that route at the outer join.
        for call in &frame.returns {
            self.effects
                .sends
                .extend(row.iter().map(|(operation, hidden)| Occurrence {
                    pc: call.pc,
                    operation: *operation,
                    hidden: hidden.clone(),
                    repeats,
                    site: site.clone(),
                }));
        }
        Ok(())
    }
}
