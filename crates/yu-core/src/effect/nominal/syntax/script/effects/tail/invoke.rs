//! A non-tail recursive use needs a fresh local window. The initial
//! invocation enters an empty delimiter. Later invocations return
//! through transparent frames, including when resumed by an outer arm.
use super::*;
use crate::{effect::nominal::syntax::script::lists, recursive::branch::handlers::Call};

#[cfg(test)]
mod arguments;
#[cfg(test)]
mod packets;

pub(super) struct Use {
    dest: usize,
    pc: usize,
    nested: bool,
    #[cfg(test)]
    arguments: Option<(usize, usize)>,
}

impl Driver<'_> {
    pub(super) fn invoke_recursive(
        &mut self,
        index: usize,
        local: &Env,
        params: Vec<(Data, usize)>,
        site: &Node,
        pure_test: bool,
    ) -> Check<Data> {
        let frame = &self.effects.tails[index];
        // recursive_body checked equality of the enclosing exits. The
        // jump target is outside every activation, so Handler::jump
        // discards the intervening windows without a recursive return.
        if !self.effects.active.starts_with(&frame.active)
            || (local.condition.is_some() && !pure_test)
            || local.loop_label.is_some()
        {
            return Err(unsupported(site));
        }
        // A recursive call inside a protected callback may already be
        // denied a delimiter before the callee adds its own boundaries.
        let mut hidden = Vec::new();
        for (i, id) in self.effects.active.iter().enumerate() {
            for &parent in self.effects.parents[id].iter() {
                let visible = local.visible.admits(*id, parent);
                if i < frame.active.len() {
                    if visible != frame.initial.visible.admits(*id, parent) {
                        return Err(unsupported(site));
                    }
                } else if !visible {
                    for (op, sig) in self.effects.catalog.ops.iter().enumerate() {
                        if sig.mark.parent == parent {
                            hidden.push((op, *id));
                        }
                    }
                }
            }
        }
        let owner = frame.entry - 1;
        let between = self.effects.active[frame.active.len()..].to_vec();
        let nested = !between.is_empty();
        #[cfg(test)]
        let arguments = match params.first() {
            Some((Data::Closure(i), _)) => Some((*i, self.cells.len())),
            _ => None,
        };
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
                        assumed_by: Some(owner),
                        packet: None,
                        ports,
                        operation,
                        pc,
                        before: graph::Before::Any,
                        origin: None,
                        hidden: Arc::from([]),
                        protected: Arc::from([]),
                        site: site.clone(),
                    });
                }
            }
        }
        let port = match self.effects.tails[index].product_result.clone() {
            Some(product) => product.port(self, site)?,
            None => Port::Pending(self.pending(lists::center(&[]))),
        };
        let dest = port.slot().unwrap();
        self.effects.tails[index].returns.push(Use {
            dest,
            pc,
            nested,
            #[cfg(test)]
            arguments,
        });
        self.emit_control(Control::Invoke(Call {
            owner,
            args,
            dest,
            between,
            protection: Vec::new(),
            hidden: hidden.into(),
        }));
        self.open_result(port, None, site)
    }

    pub(super) fn finish_recursive(
        &mut self,
        mut frame: Loop,
        result: Data,
        site: &Node,
    ) -> Check<Data> {
        #[cfg(test)]
        let trace = (self.steps.len(), frame.returns.len());
        let (out, keys) = if let Some(product) = frame.product_result.take() {
            product.pack(self, result, site)?
        } else {
            let out = self.port(result, site)?;
            let (Port::Scalar(value, _) | Port::Sequence(value) | Port::Pending(value)) = out
            else {
                return Err(unsupported(site));
            };
            for call in &frame.returns {
                self.same_layout(value, call.dest, site)?;
                self.weak.ties.push((value, call.dest));
            }
            (out, Vec::new())
        };
        self.recursive_requests(&frame)?;
        let value = out.slot().unwrap();
        let owner = frame.entry - 1;
        self.emit_control(Control::Yield(owner));
        self.emit_control(Control::Finish {
            owner,
            result: Some(value),
        });
        let limit = self.cells.len();
        let code = Code {
            collect: None,
            snapshot: true,
            first: frame.first,
            body_end: limit,
            initial: Box::default(),
            limit,
            extent: limit,
            value: Some(value),
            out: Some(value),
            after: self.steps.len(),
            clauses: Vec::new(),
        };
        self.steps[owner] = Step::Handler(Box::new(Control::Enter(code)));
        #[cfg(test)]
        arguments::observe(self, &frame);
        let mut value = self.open_result(out, None, site)?;
        for key in keys.into_iter().rev() {
            value = Data::Restricted(key, Rc::new(value));
        }
        #[cfg(test)]
        packets::observe(self, trace, &value);
        Ok(value)
    }

    fn recursive_requests(&mut self, frame: &Loop) -> Check<()> {
        // A recursive call is not an independent producer. Discard
        // its provisional events after routing through local arms.
        // Below we republish the body's escaping row at each call PC,
        // including the original visibility and packet of each send.
        let nested = frame.returns.iter().any(|call| call.nested);
        if nested {
            self.effects
                .sends
                .extract_if(frame.start.., |q| q.assumed_by == Some(frame.entry - 1))
                .for_each(drop);
        }
        let sends = &self.effects.sends[frame.start..];
        if sends.is_empty() {
            return Ok(());
        }
        let mut row = std::collections::BTreeMap::new();
        // A new delimiter was compiled with a conservative upper row.
        // Otherwise a finite reachability calculation suffices.
        let mut before_call = graph::Before::default();
        let prior = if nested {
            vec![graph::Before::Any; sends.len()]
        } else {
            let graph = graph::Graph::build(frame.entry - 1, &self.steps, &self.effects.routes);
            let calls: Vec<_> = frame.returns.iter().map(|c| c.pc).collect();
            graph.collapse(sends, &calls, &mut before_call)
        };
        for (q, before) in sends.iter().zip(prior) {
            let sig = &self.effects.catalog.ops[q.operation];
            // RecursiveForwarding.bypass. A protected callback can skip
            // every intervening handler and still reach one at entry.
            // Keep the mask on the row for operation and arm coverage.
            if nested
                && self.effects.catalog.terminal(q.operation).is_none()
                && !frame.active.iter().any(|id| {
                    self.effects.parents[id].contains(&sig.mark.parent) && !q.hidden.contains(id)
                })
            {
                return Err(self.effects.catalog.unhandled(q.operation, &q.site));
            }
            // §5.3. A shallow resume can leave only the copy at the
            // recursive call unhandled. Keep a send site with its row
            // so the diagnostic still points to the operation.
            let (group, order, _) = row
                .entry((
                    q.operation,
                    q.hidden.clone(),
                    q.protected.clone(),
                    q.packet,
                    q.assumed_by,
                ))
                .or_insert_with(|| {
                    let ports = if nested {
                        self.effects.ports.group(frame.entry - 1, q.operation, sig)
                    } else {
                        self.effects.ports.fresh(sig)
                    };
                    (ports, graph::Before::default(), q.site.clone())
                });
            order.include(&before);
            self.effects.ports.link(q.ports, *group);
        }
        for (_, order, _) in row.values_mut() {
            order.include(&before_call);
        }
        // A callback inside another callback can bypass the new
        // handlers altogether. Include that route at the outer join.
        for call in &frame.returns {
            self.effects.sends.extend(row.iter().map(
                |((operation, hidden, protected, packet, assumed_by), (ports, before, site))| {
                    Occurrence {
                        assumed_by: *assumed_by,
                        packet: *packet,
                        ports: *ports,
                        pc: call.pc,
                        operation: *operation,
                        hidden: hidden.clone(),
                        protected: protected.clone(),
                        before: before.clone(),
                        origin: None,
                        site: site.clone(),
                    }
                },
            ));
        }
        Ok(())
    }
}
