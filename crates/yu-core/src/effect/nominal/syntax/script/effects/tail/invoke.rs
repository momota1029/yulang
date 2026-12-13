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
                other => self.stage_argument(other, to, site)?,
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
                    let ports = self.effects.ports.group(owner, operation, sig);
                    self.effects.sends.push(Occurrence {
                        packet: None,
                        ports,
                        operation,
                        pc,
                        repeats: true,
                        hidden: Arc::from([]),
                        site: site.clone(),
                    });
                }
            }
        }
        let dest = self.pending(lists::center(&[]));
        self.effects.tails[index]
            .returns
            .push(Use { dest, pc, nested });
        self.emit_control(Control::Invoke(Call {
            owner,
            args,
            dest,
            between,
            hidden: Arc::default(),
        }));
        Ok(Data::Pending(dest))
    }

    pub(super) fn finish_recursive(
        &mut self,
        frame: Loop,
        result: Data,
        site: &Node,
    ) -> Check<Data> {
        self.recursive_requests(&frame, site)?;
        let out = self.port(result, site)?;
        let (Port::Scalar(value) | Port::Sequence(value) | Port::Pending(value)) = out else {
            return Err(unsupported(site));
        };
        for call in frame.returns {
            self.same_layout(value, call.dest, site)?;
            self.weak.ties.push((value, call.dest));
        }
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
        Ok(out.data(None))
    }

    fn recursive_requests(&mut self, frame: &Loop, site: &Node) -> Check<()> {
        let sends = &self.effects.sends[frame.start..];
        if sends.is_empty() {
            return Ok(());
        }
        let nested = frame.returns.iter().any(|call| call.nested);
        let mut row = std::collections::BTreeMap::new();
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
            let group = *row
                .entry((q.operation, q.hidden.clone(), q.packet))
                .or_insert_with(|| {
                    if nested {
                        self.effects.ports.group(frame.entry - 1, q.operation, sig)
                    } else {
                        self.effects.ports.fresh(sig)
                    }
                });
            self.effects.ports.link(q.ports, group);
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
                .extend(
                    row.iter()
                        .map(|((operation, hidden, packet), ports)| Occurrence {
                            packet: *packet,
                            ports: *ports,
                            pc: call.pc,
                            operation: *operation,
                            hidden: hidden.clone(),
                            repeats,
                            site: site.clone(),
                        }),
                );
        }
        Ok(())
    }
}
