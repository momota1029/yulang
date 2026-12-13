//! §4.7. Calls select value instances separately but share one inferred
//! operation row across a recursive group. Edges come from resolved calls,
//! including partial applications. Merely mentioning a name adds no edge.
use super::*;
use crate::recursive::graph::partition;
use std::collections::HashSet;

pub(super) struct Summary {
    pub after: usize,
    pub sends: Vec<Occurrence>,
    // Instruction and target signature, before forward addresses are known.
    pub calls: Vec<(usize, usize)>,
}

impl Driver<'_> {
    pub(in super::super::super) fn define_group(
        &mut self,
        group: &mut Vec<Rc<Definition>>,
    ) -> Check<()> {
        if group.is_empty() {
            return Ok(());
        }
        let mut base = self.effects.shared.len();
        let order = self.dependency_order(group);
        for &i in &order {
            let f = &group[i];
            let scheme = f.scheme.as_ref().unwrap();
            scheme
                .entry
                .set(self.effects.shared.len())
                .map_err(|_| unsupported(&f.body))?;
            self.effects.shared.push(Entry {
                owner: usize::MAX,
                first: 0,
                body: f.body.clone(),
                depth: self.depth + 1,
                requests: None,
            });
        }

        // Calls through aliases and partially applied functions can be
        // discovered late. Keep a range open until every target has code.
        let mut rows = Vec::new();
        let mut through = base;
        for i in order {
            let row = self.define_shared(&group[i])?;
            for &(_, to) in &row.calls {
                through = through.max(to);
            }
            rows.push(row);
            if through < base + rows.len() {
                self.close_range(base, &mut rows);
                base += rows.len();
                rows.clear();
            }
        }
        debug_assert!(rows.is_empty());
        group.clear();
        Ok(())
    }

    // Schedule likely callees first so an enclosing handler can use
    // their completed rows even when the declarations are reversed.
    // These references are only a scheduling hint. They confer no
    // visibility or operation permissions.
    fn dependency_order(&self, group: &[Rc<Definition>]) -> Vec<usize> {
        if group.len() == 1 {
            return vec![0];
        }
        let ids: HashMap<_, _> = group
            .iter()
            .enumerate()
            .map(|(i, f)| (Rc::as_ptr(f), i))
            .collect();
        let edges: Vec<Vec<usize>> = group
            .iter()
            .map(|f| {
                let env = Env::at(f.position);
                f.body
                    .descendants()
                    .filter(|node| node.kind() == K::IdentifierExpression)
                    .filter_map(|node| {
                        let name = identifier(&node).ok()?;
                        let Data::Function(target) =
                            self.lookup_value(&env, &name, &node).ok()??
                        else {
                            return None;
                        };
                        ids.get(&Rc::as_ptr(&target)).copied()
                    })
                    .collect()
            })
            .collect();
        partition(&edges, std::iter::empty())
            .members
            .into_iter()
            .flatten()
            .collect()
    }

    fn close_range(&mut self, base: usize, rows: &mut [Summary]) {
        if rows.len() == 1 {
            self.publish_row(base, rows, &[0]);
            return;
        }
        let edges: Vec<Vec<_>> = rows
            .iter()
            .map(|row| row.calls.iter().map(|&(_, to)| to - base).collect())
            .collect();
        for members in partition(&edges, std::iter::empty()).members {
            self.publish_row(base, rows, &members);
        }
    }

    fn publish_row(&mut self, base: usize, rows: &mut [Summary], members: &[usize]) {
        let mut row = Vec::new();
        let mut repeats = false;
        let mut seen = HashSet::new();
        for &i in members {
            let item = &mut rows[i];
            let mut recursive = Vec::new();
            for (pc, to) in item.calls.drain(..) {
                let target = &self.effects.shared[to];
                let Step::Handler(op) = &mut self.steps[pc] else {
                    unreachable!()
                };
                let Control::Invoke(call) = op.as_mut() else {
                    unreachable!()
                };
                if call.owner == usize::MAX {
                    call.owner = target.owner;
                    for (dest, _) in &mut call.args {
                        *dest += target.first;
                    }
                }
                // Components are visited dependency first. Only targets
                // in this component still lack a row.
                if let Some(events) = &target.requests {
                    item.sends.extend(events.iter().cloned().map(|mut q| {
                        q.pc = pc;
                        q
                    }));
                } else {
                    recursive.push(pc);
                }
            }
            // Two sends or recursive calls must be reachable *in sequence*.
            // A request confined to a base case can still be one-shot.
            if !repeats && (!item.sends.is_empty() || !recursive.is_empty()) {
                repeats = graph::Graph::multiple(
                    self.effects.shared[base + i].owner,
                    &self.steps[..item.after],
                    &self.effects.routes,
                    &item.sends,
                    recursive.into_iter(),
                );
            }
            // Do not enumerate paths through a diamond of callers. Retain
            // distinct payload and reply constraints for the same operation.
            row.extend(
                item.sends
                    .drain(..)
                    .filter(|q| seen.insert((q.operation, q.packet, q.ports))),
            );
        }
        if repeats {
            for q in &mut row {
                q.repeats = true;
            }
        }
        let row: Rc<[_]> = row.into();
        for &i in members {
            self.effects.shared[base + i].requests = Some(row.clone());
        }
    }
}
