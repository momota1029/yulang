//! §7.3. Project the tests on the paths of one symbolic or concrete
//! origin before generalizing a scheme.
use super::*;
use project::Boundary;
mod batch;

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
            .then_some(plan)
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
        sources: &[Id],
        to: Id,
        mask: &Permission,
        consumer: impl Fn(Id) -> Option<Id>,
        require_dynamic: bool,
    ) -> Option<Box<Plan>> {
        let g = self;
        let mut cuts = HashMap::new();
        let mut dynamic = false;
        visit(
            to,
            |i| &g.rows[i],
            |i| {
                if let Some(receiver) = consumer(i) {
                    let inner = &g.calls[&i].1;
                    cuts.insert(i, Transfer::Consume(receiver, mask.intersect(inner)));
                    dynamic = true;
                } else if let Some(keys) = g.handled.get(&i) {
                    let removed: Vec<_> =
                        keys.iter().copied().filter(|k| mask.allows(k.0)).collect();
                    if !removed.is_empty() {
                        cuts.insert(i, Transfer::Remove(removed));
                    }
                }
            },
        );
        if !dynamic && require_dynamic {
            return None;
        }
        for src in sources {
            cuts.remove(src);
        }
        cuts.remove(&to);
        let mut ids = vec![to];
        ids.extend(cuts.keys().copied());
        ids[1..].sort_unstable();
        let mut index: HashMap<_, _> = ids.iter().enumerate().map(|(i, &id)| (id, i + 1)).collect();
        index.extend(sources.iter().map(|&id| (id, 0)));
        let mut nodes = Vec::with_capacity(ids.len());
        let mut seen = HashSet::new();
        let mut work = Vec::new();
        for id in ids {
            let mut incoming = Vec::new();
            seen.clear();
            work.extend_from_slice(&g.rows[id]);
            while let Some(i) = work.pop() {
                if seen.insert(i) {
                    if let Some(&j) = index.get(&i) {
                        incoming.push(j);
                    } else {
                        work.extend_from_slice(&g.rows[i]);
                    }
                }
            }
            nodes.push((incoming, cuts.remove(&id).unwrap_or(Transfer::Copy)));
        }
        Some(Box::new(Plan { nodes }))
    }
}
