//! §7.3. Project the tests on the paths of one symbolic or concrete
//! origin before generalizing a scheme.
use super::*;
use project::Boundary;
mod batch;
#[cfg(test)]
mod observations;

// Scratch for one immutable graph while reading a boundary or staging
// calls. A new generation costs O(1) even after a very wide frontier.
#[derive(Default)]
pub(super) struct Walk {
    generation: usize,
    seen: Vec<usize>,
    index: Vec<Id>,
    head: Vec<Id>,
    #[cfg(test)]
    traced: usize,
    #[cfg(test)]
    recorded: observations::Region,
    work: Vec<Id>,
}

impl Walk {
    fn begin(&mut self, g: &Graph) {
        self.reserve_marks(g.rows.len());
    }

    fn reserve_marks(&mut self, size: usize) {
        if self.seen.len() < size {
            self.seen.resize(size, 0);
        }
        if self.generation == usize::MAX {
            self.seen.fill(0);
            self.generation = 0;
        }
        self.generation += 1;
    }

    fn first(&mut self, i: Id) -> bool {
        std::mem::replace(&mut self.seen[i], self.generation) != self.generation
    }

    pub(super) fn values(&mut self, g: &Graph, start: Id, mut add: impl FnMut(Id)) {
        // Keep isolated scalar projections sparse. In particular, don't
        // initialize one graph-sized array per name in a destructuring,
        // recursive group or module-wide weak solution.
        if self.seen.is_empty() || g.members.len() > 1 || !g.shared.is_empty() {
            return visit(start, |i| &g.ports[i].before, add);
        }
        self.reserve_marks(g.ports.len());
        self.work.push(start);
        while let Some(i) = self.work.pop() {
            if self.first(i) {
                add(i);
                self.work.extend_from_slice(&g.ports[i].before);
            }
        }
    }

    fn bypass(
        &mut self,
        g: &Graph,
        key: Key,
        sources: &[Id],
        to: Id,
        skip: impl Fn(Id) -> bool,
    ) -> bool {
        self.begin(g);
        let stamp = self.generation;
        let seen = &mut self.seen;
        self.work.extend(sources.iter().rev().copied());
        #[cfg(test)]
        let mut visits = Vec::new();
        let direct = g.traverse(
            key,
            &mut self.work,
            |i| {
                let first = std::mem::replace(&mut seen[i], stamp) != stamp;
                #[cfg(test)]
                if first {
                    visits.push(i);
                }
                first
            },
            &skip,
            |i| i == to,
        );
        #[cfg(test)]
        routes::observations::bypass(g, key, sources, to, skip, &visits, direct);
        direct
    }

    // Every later predecessor walk stays within this region. Forget
    // labels left by earlier results, including batch projection.
    pub(super) fn region(&mut self, g: &Graph, root: Id) -> Vec<Id> {
        self.begin(g);
        self.index.resize(g.rows.len(), Id::MAX);
        let mut region = Vec::new();
        self.work.push(root);
        while let Some(i) = self.work.pop() {
            if self.first(i) {
                self.index[i] = Id::MAX;
                region.push(i);
                self.work.extend_from_slice(&g.rows[i]);
            }
        }
        #[cfg(test)]
        self.recorded.begin(&region);
        region
    }
}

impl Boundary {
    // A concrete origin can still pass through a formal callback, as
    // in f (ask::get()). A separate unconditional emission of the same
    // operation must survive even if this callback discards its argument.
    pub(super) fn operation(
        &self,
        g: &Graph,
        op: &Operation,
        to: Id,
        candidates: &[Id],
    ) -> Option<Box<Plan>> {
        let key = (op.parent, op.op);
        let sources = &self.emitted[&key];
        // One backwards projection for all emissions of this operation.
        // Each consumer still tests only the paths going through it.
        let mut walk = self.walk.borrow_mut();
        let direct = walk.bypass(g, key, sources, to, |i| self.consumers.contains_key(&i));
        #[cfg(test)]
        walk.recorded.restrict(self, g);
        let mut plan = g.project_region(
            &mut walk,
            sources,
            (to, candidates),
            &Permission::Glob,
            |site| {
                self.consumers
                    .get(&site)
                    .copied()
                    .filter(|_| g.visible(site).contains(op))
            },
            true,
        )?;
        // A direct route entails the current emission, but another
        // route can still defer that same key to a later arrow. Preserve
        // both, including direct paths outside the ordinary row edges.
        #[cfg(test)]
        let original = observations::before(&plan);
        if direct && !plan.nodes[0].0.contains(&0) {
            plan.nodes[0].0.push(0);
        }
        #[cfg(test)]
        observations::bypass(direct, original, &plan);
        plan.reaches(|edge| !matches!(edge,Transfer::Remove(keys) if keys.contains(&key)))
            .then(|| Box::new(Plan::Graph(plan)))
    }

    // Project only the filters between this particular origin and the
    // result. A caller reopens the graph with its own actual consumers.
    pub(super) fn plan(&self, g: &Graph, from: Id, to: Id) -> Option<Box<Plan>> {
        if self.consumers.is_empty() {
            return None;
        }
        let reached = self.through.reached(from);
        #[cfg(test)]
        let origin = self
            .through
            .evidence
            .as_ref()
            .map(|log| log.origin(from, &reached));
        if reached.is_empty() {
            #[cfg(test)]
            if let Some(proof) = origin {
                proof.absent();
            }
            return None;
        }
        let hidden = Permission::Hidden;
        let mask = g.contract(from).map_or(&hidden, |a| &a.permission);
        let mut walk = self.walk.borrow_mut();
        #[cfg(test)]
        {
            walk.recorded.origin = origin;
        }
        let plan = g.project_plan(
            &mut walk,
            &[from],
            to,
            mask,
            |site| {
                self.consumers
                    .get(&site)
                    .copied()
                    .filter(|_| reached.contains(&site))
            },
            true,
        );
        #[cfg(test)]
        {
            walk.recorded.origin = None;
        }
        plan.map(|p| Box::new(Plan::Graph(p)))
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
        let region = walk.region(self, to);
        self.project_region(
            walk,
            sources,
            (to, &region),
            mask,
            consumer,
            require_dynamic,
        )
    }

    // Project several concrete operations over a single reverse slice.
    // Calls and subtractions are the only possible cut points. Which
    // of them actually cut still depends on each operation and mask.
    fn project_region(
        &self,
        walk: &mut Walk,
        sources: &[Id],
        (to, candidates): (Id, &[Id]),
        mask: &Permission,
        consumer: impl Fn(Id) -> Option<Id>,
        require_dynamic: bool,
    ) -> Option<GraphPlan> {
        let g = self;
        let mut cuts = Vec::new();
        let mut dynamic = false;
        #[cfg(test)]
        let mut trace = observations::Trace::default();
        for &i in candidates {
            walk.index[i] = Id::MAX;
            let receiver = consumer(i);
            #[cfg(test)]
            trace.candidate(i, receiver);
            if let Some(receiver) = receiver {
                let inner = &g.calls[&i].1;
                cuts.push((i, Transfer::Consume(receiver, mask.intersect(inner))));
                dynamic = true;
            } else if let Some(keys) = g.handled.get(&i) {
                let removed: Vec<_> = keys.iter().copied().filter(|k| mask.allows(k.0)).collect();
                if !removed.is_empty() {
                    cuts.push((i, Transfer::Remove(removed)));
                }
            }
        }
        if !dynamic && require_dynamic {
            #[cfg(test)]
            trace.finish(
                g,
                &walk.recorded,
                (sources, to),
                mask,
                require_dynamic,
                None,
            );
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
            #[cfg(test)]
            trace.start(id);
            let mut incoming = Vec::new();
            walk.begin(g);
            walk.work.extend_from_slice(&g.rows[id]);
            while let Some(i) = walk.work.pop() {
                if walk.first(i) {
                    #[cfg(test)]
                    trace.visit(i);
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
        // A source of one operation need not be a candidate for the
        // next one. It must not remain labelled as that next input.
        for &src in sources {
            walk.index[src] = Id::MAX;
        }
        let plan = GraphPlan { nodes };
        #[cfg(test)]
        trace.finish(
            g,
            &walk.recorded,
            (sources, to),
            mask,
            require_dynamic,
            Some(&plan),
        );
        Some(plan)
    }
}
