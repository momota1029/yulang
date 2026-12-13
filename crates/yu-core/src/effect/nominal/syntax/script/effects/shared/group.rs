//! §4.7. Calls select value instances separately but share one inferred
//! operation row across a recursive group. Edges come from resolved calls,
//! including partial applications. Merely mentioning a name adds no edge.
use super::*;
use crate::recursive::graph::partition;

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
        let mut nodes = group.to_vec();
        let mut ids: HashMap<_, _> = group
            .iter()
            .enumerate()
            .map(|(i, f)| (Rc::as_ptr(f), i))
            .collect();
        let mut edges = Vec::with_capacity(nodes.len());
        // An inline helper still imposes an ordering constraint. Keep
        // it as an intermediate vertex instead of copying its edges to
        // each caller or enumerating paths through curried applications.
        while let Some(f) = nodes.get(edges.len()).cloned() {
            let env = Env::at(f.position);
            let mut outgoing = Vec::new();
            for token in &f.references {
                let Some(site) = token.parent() else { continue };
                let Ok(Some(mut value)) = self.lookup_global(&env, token.text(), &site) else {
                    continue;
                };
                while let Data::Restricted(_, underlying) = value {
                    value = underlying;
                }
                let target = match value {
                    Data::Function(f) => f,
                    Data::Partial(p) => p.target(),
                    _ => continue,
                };
                if target
                    .scheme
                    .as_ref()
                    .is_some_and(|s| s.entry.get().is_some())
                {
                    continue;
                }
                let id = *ids.entry(Rc::as_ptr(target)).or_insert_with(|| {
                    nodes.push(target.clone());
                    nodes.len() - 1
                });
                outgoing.push(id);
            }
            edges.push(outgoing);
        }
        partition(&edges, std::iter::empty())
            .members
            .into_iter()
            .flatten()
            .filter(|&i| i < group.len())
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
        let mut row: Vec<Occurrence> = Vec::new();
        let mut before_call = graph::Before::default();
        let mut seen = HashMap::new();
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
            if item.sends.is_empty() && recursive.is_empty() {
                continue;
            }
            let graph = Rc::new(graph::Graph::build(
                self.effects.shared[base + i].owner,
                &self.steps[..item.after],
                &self.effects.routes,
            ));
            if members.len() == 1
                && recursive.is_empty()
                && graph::Origin::preserve(graph.clone(), &mut item.sends)
            {
                row.append(&mut item.sends);
                continue;
            }
            let prior = graph.collapse(&item.sends, &recursive, &mut before_call);
            for (mut q, before) in item.sends.drain(..).zip(prior) {
                // Retain distinct payload and reply constraints, union
                // predecessors when two paths carry the same constraint.
                let key = (q.operation, q.packet, q.ports);
                let index = *seen.entry(key).or_insert(row.len());
                if index == row.len() {
                    q.origin = None;
                    q.before = before;
                    row.push(q);
                } else {
                    row[index].before.include(&before);
                }
            }
        }
        for q in &mut row {
            q.before.include(&before_call);
        }
        let row: Rc<[_]> = row.into();
        for &i in members {
            self.effects.shared[base + i].requests = Some(row.clone());
        }
    }
}
