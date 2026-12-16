//! §7.3. Project the tests on the paths of one symbolic or concrete
//! origin before generalizing a scheme.
use super::*;
use project::Boundary;
mod batch;

// Scratch for one immutable graph while reading a boundary or staging
// calls. A new generation costs O(1) even after a very wide frontier.
#[derive(Default)]
pub(super) struct Walk {
    generation: usize,
    seen: Vec<usize>,
    index: Vec<Id>,
    work: Vec<Id>,
}

impl Walk {
    fn begin(&mut self, g: &Graph) {
        self.seen.resize(g.rows.len(), 0);
        if self.generation == usize::MAX {
            self.seen.fill(0);
            self.generation = 0;
        }
        self.generation += 1;
    }

    fn first(&mut self, i: Id) -> bool {
        std::mem::replace(&mut self.seen[i], self.generation) != self.generation
    }
}

impl Boundary {
    // A concrete origin can still pass through a formal callback, as
    // in f (ask::get()). A separate unconditional emission of the same
    // operation must survive even if this callback discards its argument.
    pub(super) fn operation(&self, g: &Graph, op: &Operation, to: Id) -> Option<Box<Plan>> {
        let key = (op.parent, op.op);
        let sources = &self.emitted[&key];
        // One backwards projection for all emissions of this operation.
        // Each consumer still tests only the paths going through it.
        let mut seen = HashSet::new();
        for &from in sources {
            if g.filtered(
                from,
                key,
                &mut seen,
                |i| self.consumers.contains_key(&i),
                |i| i == to,
            ) {
                return None;
            }
        }
        let plan = g.project_plan(
            &mut self.walk.borrow_mut(),
            sources,
            to,
            &Permission::Glob,
            |site| {
                self.consumers
                    .get(&site)
                    .copied()
                    .filter(|_| g.visible(site).contains(op))
            },
            true,
        )?;
        // A protection bypass can lie outside the ordinary row edges.
        plan.reaches(|edge| !matches!(edge,Transfer::Remove(keys) if keys.contains(&key)))
            .then(|| Box::new(Plan::Graph(plan)))
    }

    // Project only the filters between this particular origin and the
    // result. A caller reopens the graph with its own actual consumers.
    pub(super) fn plan(&self, g: &Graph, from: Id, to: Id) -> Option<Box<Plan>> {
        if self.consumers.is_empty() {
            return None;
        }
        let hidden = Permission::Hidden;
        let mask = g.contract(from).map_or(&hidden, |a| &a.permission);
        g.project_plan(
            &mut self.walk.borrow_mut(),
            &[from],
            to,
            mask,
            |site| {
                self.consumers.get(&site).copied().filter(|_| {
                    self.through
                        .get(&site)
                        .is_some_and(|origins| origins.contains(&from))
                })
            },
            true,
        )
        .map(|p| Box::new(Plan::Graph(p)))
    }
}

impl Graph {
    pub(super) fn depends_on(&self, to: Id, from: Id) -> bool {
        let mut found = false;
        visit(to, |i| &self.rows[i], |i| found |= i == from);
        found
    }

    // Keep only tests on paths from the supplied origin. A nested
    // callback is still symbolic when its caller is generalized.
    pub(super) fn project_plan(
        &self,
        walk: &mut Walk,
        sources: &[Id],
        to: Id,
        mask: &Permission,
        consumer: impl Fn(Id) -> Option<Id>,
        require_dynamic: bool,
    ) -> Option<GraphPlan> {
        let g = self;
        let mut cuts = Vec::new();
        let mut dynamic = false;
        walk.begin(g);
        walk.index.resize(g.rows.len(), Id::MAX);
        walk.work.push(to);
        while let Some(i) = walk.work.pop() {
            if !walk.first(i) {
                continue;
            }
            // Every predecessor used below is reachable from to, so
            // clearing only this slice also invalidates old node labels.
            walk.index[i] = Id::MAX;
            if let Some(receiver) = consumer(i) {
                let inner = &g.calls[&i].1;
                cuts.push((i, Transfer::Consume(receiver, mask.intersect(inner))));
                dynamic = true;
            } else if let Some(keys) = g.handled.get(&i) {
                let removed: Vec<_> = keys.iter().copied().filter(|k| mask.allows(k.0)).collect();
                if !removed.is_empty() {
                    cuts.push((i, Transfer::Remove(removed)));
                }
            }
            walk.work.extend_from_slice(&g.rows[i]);
        }
        if !dynamic && require_dynamic {
            return None;
        }

        // Input 0 takes precedence over output 1 on a back edge.
        walk.index[to] = 1;
        for &src in sources {
            walk.index[src] = 0;
        }
        cuts.retain(|(i, _)| walk.index[*i] == Id::MAX);
        cuts.sort_unstable_by_key(|(i, _)| *i);
        for (j, &(i, _)) in cuts.iter().enumerate() {
            walk.index[i] = j + 2;
        }
        let mut nodes = Vec::with_capacity(cuts.len() + 1);
        for (id, transfer) in std::iter::once((to, Transfer::Copy)).chain(cuts) {
            let mut incoming = Vec::new();
            walk.begin(g);
            walk.work.extend_from_slice(&g.rows[id]);
            while let Some(i) = walk.work.pop() {
                if walk.first(i) {
                    let j = walk.index[i];
                    if j == Id::MAX {
                        walk.work.extend_from_slice(&g.rows[i]);
                    } else {
                        incoming.push(j);
                    }
                }
            }
            nodes.push((incoming, transfer));
        }
        Some(GraphPlan { nodes })
    }
}
