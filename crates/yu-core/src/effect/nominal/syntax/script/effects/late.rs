//! Unit functions carried round a loop may come from a handler in its
//! body. Enter with the caller's alternatives, and link the result
//! family after compiling the handler. The extra dispatch block is
//! inside the same delimiter and jumps back to the original call site.
use super::*;
use crate::recursive::branch::handlers::Closing;
use std::collections::HashSet;

pub(super) struct Table {
    pub root: usize,
    extra: Option<usize>,
    pending: Vec<Call>,
    sealed: bool,
}

struct Call {
    owner: usize,
    gate: usize,
    from: usize,
    after: usize,
    out: Port,
    env: Env,
    site: Node,
}

impl Table {
    pub fn accepts(&self, i: usize) -> bool {
        self.root == i || self.extra == Some(i)
    }
}

impl Driver<'_> {
    pub(super) fn prepare_thunks(
        &mut self,
        local: &mut Env,
        names: &[String],
        site: &Node,
    ) -> Check<Option<Table>> {
        let mut initial = Vec::new();
        let mut first: Option<&Callback> = None;
        for name in names {
            if let Some(Data::Callback(f)) = local.get(name) {
                if !f.unit_thunk() {
                    continue;
                }
                if first.is_some_and(|a| !a.interchangeable(f, local, &self.effects)) {
                    return Ok(None);
                }
                first = Some(f);
                initial.push((name, f.callee.clone()));
            }
        }
        if initial.is_empty() {
            return Ok(None);
        }
        let ports = initial
            .iter()
            .map(|(_, f)| self.port(f.clone(), site))
            .collect::<Check<Vec<_>>>()?;
        let Port::Closure(root) = self.join_closures(&ports, site)? else {
            return Err(mismatch(site));
        };
        for ((name, _), p) in initial.into_iter().zip(ports) {
            let Some(Data::Callback(cb)) = local.names.get_mut(name) else {
                return Err(unsupported(site));
            };
            let slot = self.copy_closure(root, site)?;
            self.steps.push(Step::Set {
                to: slot,
                from: p.slot().ok_or_else(|| mismatch(site))?,
            });
            Rc::make_mut(cb).callee = Data::Closure(slot);
        }
        Ok(Some(Table {
            root,
            extra: None,
            pending: Vec::new(),
            sealed: false,
        }))
    }

    pub(super) fn loop_thunk(
        &mut self,
        index: usize,
        from: usize,
        scope: apply::CallScope<'_>,
        arg: Data,
        site: &Node,
    ) -> Check<Data> {
        let frame = &mut self.effects.tails[index];
        let table = frame.table.as_mut().ok_or_else(|| unsupported(site))?;
        let owner = self
            .effects
            .active
            .last()
            .copied()
            .filter(|id| !frame.active.contains(id));
        let Some(owner) = owner.filter(|_| !table.sealed) else {
            table.sealed = true;
            return self.dispatch(from, site, |d, f| d.supply_in(scope, f, arg.clone(), site));
        };
        let gate = self.steps.len();
        self.steps.push(Step::Jump(gate + 1));
        let value = self.dispatch(from, site, |d, f| d.supply_in(scope, f, arg.clone(), site))?;
        let source = self.port(value, site)?;
        let out = match source {
            Port::Scalar(i, _) | Port::Sequence(i) | Port::Pending(i) => {
                let out = self.copy_port(source, Expr::Read(i + 1));
                self.steps.push(Step::Set {
                    to: out.slot().unwrap(),
                    from: i,
                });
                out
            }
            Port::Unit | Port::Never => source,
            _ => return Err(unsupported(site)),
        };
        let call = Call {
            owner,
            gate,
            from,
            after: self.steps.len(),
            out,
            env: scope.body.clone(),
            site: site.clone(),
        };
        self.effects.tails[index]
            .table
            .as_mut()
            .unwrap()
            .pending
            .push(call);
        Ok(out.data(None))
    }

    // The late block may repeat or resume a previous invocation. Model
    // its local requests at the gate before computing the action graph.
    // Keep nonlocal requests with exactly the visibility of the original
    // computation. A new capability cannot appear on the back edge.
    pub(super) fn note_late_operations(&mut self, owner: usize, spec: &Template, start: usize) {
        let end = self.effects.sends.len();
        for frame in &self.effects.tails {
            let Some(table) = &frame.table else { continue };
            for call in table.pending.iter().filter(|c| c.owner == owner) {
                let mut seen = HashSet::new();
                let local = spec
                    .arms
                    .operations
                    .iter()
                    .map(|(id, _, _)| (*id, Arc::from([]), Arc::from([]), None));
                let external = self.effects.sends[start..end]
                    .iter()
                    .filter(|q| call.gate < q.pc && q.pc < call.after)
                    .map(|q| {
                        (
                            q.operation,
                            q.hidden.clone(),
                            q.protected.clone(),
                            q.assumed_by,
                        )
                    });
                let events: Vec<_> = local
                    .chain(external)
                    .filter(|key| seen.insert(key.clone()))
                    .map(|(operation, hidden, protected, assumed_by)| Occurrence {
                        protected,
                        assumed_by,
                        packet: None,
                        ports: self
                            .effects
                            .ports
                            .fresh(&self.effects.catalog.ops[operation]),
                        pc: call.gate,
                        hidden,
                        operation,
                        before: graph::Before::Any,
                        origin: None,
                        site: call.site.clone(),
                    })
                    .collect();
                self.effects.sends.extend(events);
            }
        }
    }

    pub(super) fn complete_thunks(
        &mut self,
        owner: usize,
        families: &[usize],
        action: &[Occurrence],
        site: &Node,
    ) -> Check<()> {
        for index in 0..self.effects.tails.len() {
            let Some(table) = self.effects.tails[index].table.as_mut() else {
                continue;
            };
            if !table.pending.iter().any(|c| c.owner == owner) {
                continue;
            }
            if table.pending.iter().any(|c| c.owner != owner) {
                return Err(unsupported(site));
            }
            let calls = std::mem::take(&mut table.pending);
            if families.is_empty() {
                table.sealed = true;
                continue;
            }
            let [family] = families else {
                return Err(unsupported(site));
            };
            if table.sealed {
                return Err(unsupported(site));
            }
            table.sealed = true;
            table.extra = Some(*family);
            let root = table.root;
            let Port::Closure(all) =
                self.join_closures(&[Port::Closure(root), Port::Closure(*family)], site)?
            else {
                return Err(mismatch(site));
            };
            let variants = self.effects.closures[&all].clone();
            self.effects.closures.insert(root, variants);
            self.effects.active.push(owner);
            for call in calls {
                let start = self.effects.sends.len();
                let gate = call.gate;
                self.late_block(*family, call)?;
                // A late variant must have the same possible receivers as
                // its gate. A delimiter for another family matters to a
                // future resumption, but cannot receive this payload.
                // Keep the full masks on the gate's individual occurrences.
                let receivers = |q: &Occurrence| {
                    let parent = self.effects.catalog.ops[q.operation].mark.parent;
                    let hidden = q
                        .hidden
                        .iter()
                        .copied()
                        .filter(|id| {
                            self.effects
                                .parents
                                .get(id)
                                .is_some_and(|ps| ps.contains(&parent))
                        })
                        .collect::<Vec<_>>();
                    (q.operation, hidden)
                };
                // Factor the flow through one pair of ports per receiver
                // set rather than linking every variant to every gate slot.
                let mut allowed = HashMap::new();
                for q in action.iter().filter(|q| q.pc == gate) {
                    let link = allowed.entry(receivers(q)).or_insert_with(|| {
                        self.effects
                            .ports
                            .fresh(&self.effects.catalog.ops[q.operation])
                    });
                    self.effects.ports.link(*link, q.ports);
                }
                for q in self.effects.sends.drain(start..) {
                    let to = allowed
                        .get(&receivers(&q))
                        .ok_or_else(|| unsupported(site))?;
                    self.effects.ports.link(q.ports, *to);
                }
            }
            self.effects.active.pop();
        }
        Ok(())
    }

    fn late_block(&mut self, family: usize, c: Call) -> Check<()> {
        let tags = self.effects.closures[&family]
            .iter()
            .map(|v| v.tag)
            .collect();
        let gate = Closing::Route {
            from: c.from,
            tags,
            target: self.steps.len(),
        };
        self.steps[c.gate] = Step::Handler(Box::new(Control::Closing(gate)));
        let slot = self.copy_closure(family, &c.site)?;
        self.steps.push(Step::Set {
            to: slot,
            from: c.from,
        });
        let value = self.call_closure(
            slot,
            apply::CallScope::direct(&c.env),
            Data::unit(),
            &c.site,
        )?;
        let from = self.port(value, &c.site)?;
        match (from, c.out) {
            (
                Port::Scalar(from, _) | Port::Sequence(from) | Port::Pending(from),
                Port::Scalar(to, _) | Port::Sequence(to) | Port::Pending(to),
            ) => {
                self.same_layout(from, to, &c.site)?;
                self.weak.ties.push((from, to));
                self.steps.push(Step::Set { to, from });
            }
            (Port::Unit, Port::Unit) | (Port::Never, _) => (),
            _ => return Err(mismatch(&c.site)),
        }
        self.steps.push(Step::Jump(c.after));
        Ok(())
    }
}
