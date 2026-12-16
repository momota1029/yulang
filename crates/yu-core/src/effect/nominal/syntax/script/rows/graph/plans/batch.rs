//! Project the callback tests for several independent input rows at once.
//! A consumer is a cut for precisely the origins in Boundary::through.
//! When walking back from a result, a consumer outside an origin's cuts
//! cannot lead to that origin, so it is safe to stop there for everyone.
use super::*;

// Pending nodes use graph row IDs. Node 1 is the result. The remaining
// nodes are appended in ascending site order, just as in project_plan.
struct Pending(Vec<(Id, Vec<Id>)>);

impl Pending {
    fn edge(&mut self, dst: Id, pred: Id) {
        if self.0.last().is_none_or(|entry| entry.0 != dst) {
            self.0.push((dst, Vec::new()));
        }
        self.0.last_mut().unwrap().1.push(pred);
    }
}

impl Boundary {
    pub(in super::super) fn batch_plans(
        &self,
        g: &Graph,
        to: Id,
        origins: &[Id],
        mut sites: Vec<Id>,
    ) -> Option<HashMap<Id, Box<Plan>>> {
        // A subtraction can cut one permission but pass another. An
        // intermediate origin must stop its own walk but allow others
        // to continue. Keep the individual projection for those cases.
        if origins.len() < 2
            || sites.is_empty()
            || !g.handled.is_empty()
            || origins.iter().any(|&i| !g.rows[i].is_empty())
        {
            return None;
        }
        let mut pending = HashMap::<Id, Pending>::new();
        sites.sort_unstable();
        for site in &sites {
            for &src in &self.through[site] {
                pending
                    .entry(src)
                    .or_insert_with(|| Pending(vec![(to, Vec::new())]));
            }
        }
        // Mark by destination so clearing a wide frontier never costs
        // its full capacity again for every narrow one.
        let mut seen = HashMap::new();
        let mut work = Vec::new();
        for dst in std::iter::once(to).chain(sites.into_iter().filter(|&id| id != to)) {
            work.extend_from_slice(&g.rows[dst]);
            while let Some(i) = work.pop() {
                if seen.insert(i, dst) == Some(dst) {
                    continue;
                }
                if i == to {
                    // A back edge to the output is a cut in every plan.
                    if dst == to {
                        for p in pending.values_mut() {
                            p.edge(dst, i);
                        }
                    } else {
                        for &src in &self.through[&dst] {
                            pending.get_mut(&src)?.edge(dst, i);
                        }
                    }
                } else if self.consumers.contains_key(&i) {
                    if let Some(sources) = self.through.get(&i) {
                        for &src in sources {
                            pending.get_mut(&src)?.edge(dst, i);
                        }
                    }
                } else if self.tails.contains_key(&i) {
                    if let Some(p) = pending.get_mut(&i) {
                        p.edge(dst, i);
                    }
                } else {
                    work.extend_from_slice(&g.rows[i]);
                }
            }
        }
        // A cut has a path from each of its origins, hence at least one
        // incoming edge. Label predecessors only after recording all cuts:
        // cycles can refer to a site with a larger row ID.
        let mut plans = HashMap::with_capacity(pending.len());
        for (src, Pending(entries)) in pending {
            let mut index = HashMap::with_capacity(entries.len() + 1);
            index.insert(src, 0);
            index.extend(entries.iter().enumerate().map(|(i, &(id, _))| (id, i + 1)));
            let mask = g
                .contract(src)
                .map_or(&Permission::Hidden, |a| &a.permission);
            let mut nodes = Vec::with_capacity(entries.len());
            for (id, mut incoming) in entries {
                for pred in &mut incoming {
                    *pred = *index.get(pred)?;
                }
                let transfer = if id == to {
                    Transfer::Copy
                } else {
                    Transfer::Consume(self.consumers[&id], mask.intersect(&g.calls[&id].1))
                };
                nodes.push((incoming, transfer));
            }
            plans.insert(src, Box::new(Plan { nodes }));
        }
        Some(plans)
    }
}

#[cfg(test)]
mod tests;
