//! Project the callback tests for several independent input rows at once.
//! A consumer is a cut for precisely the origins in Boundary::through.
//! When walking back from a result, a consumer outside an origin's cuts
//! cannot lead to that origin, so it is safe to stop there for everyone.
use super::*;

// Edges are grouped by destination: the result first, then the tests
// in ascending site order. Keep them flat until we know whether a
// general graph (joins or cycles) is needed.
#[derive(Default)]
struct Pending(Vec<(Id, Id)>);

impl Pending {
    fn edge(&mut self, dst: Id, pred: Id) {
        self.0.push((dst, pred));
    }

    // Follow the unique predecessor from the output back to src.
    // Every test must be visited exactly once. Row numbers are not
    // necessarily in path order. Validate stale offsets by destination.
    fn chain(&self, to: Id, src: Id, index: &mut [Id], path: &mut Vec<Id>) -> bool {
        if self.0.len() < 3 || self.0[0].0 != to {
            return false;
        }
        let mut last = None;
        for (j, &(dst, _)) in self.0.iter().enumerate() {
            if last == Some(dst) {
                return false;
            }
            index[dst] = j;
            last = Some(dst);
        }
        path.clear();
        let mut current = self.0[0].1;
        for _ in 1..self.0.len() {
            if current == src || current == to {
                return false;
            }
            let Some(&(dst, pred)) = self.0.get(index[current]) else {
                return false;
            };
            if current != dst {
                return false;
            }
            path.push(dst);
            current = pred;
        }
        current == src
    }

    fn grouped(self, to: Id) -> Vec<(Id, Vec<Id>)> {
        let mut entries = vec![(to, Vec::new())];
        for (dst, pred) in self.0 {
            if entries.last().unwrap().0 != dst {
                entries.push((dst, Vec::new()));
            }
            entries.last_mut().unwrap().1.push(pred);
        }
        entries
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
                pending.entry(src).or_default();
            }
        }
        let mut walk = self.walk.borrow_mut();
        let mut work = Vec::new();
        for dst in std::iter::once(to).chain(sites.into_iter().filter(|&id| id != to)) {
            walk.begin(g);
            work.extend_from_slice(&g.rows[dst]);
            while let Some(i) = work.pop() {
                if !walk.first(i) {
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
        let mut chains = ChainBuilder::default();
        let mut path = Vec::new();
        walk.index.resize(g.rows.len(), Id::MAX);
        for (src, edges) in pending {
            let mask = g
                .contract(src)
                .map_or(&Permission::Hidden, |a| &a.permission);
            let test = |id| (self.consumers[&id], mask.intersect(&g.calls[&id].1));
            if edges.chain(to, src, &mut walk.index, &mut path) {
                chains.add(src, path.iter().copied().map(test));
                continue;
            }
            let entries = edges.grouped(to);
            let mut index = HashMap::with_capacity(entries.len() + 1);
            index.insert(src, 0);
            index.extend(entries.iter().enumerate().map(|(i, &(id, _))| (id, i + 1)));
            let mut nodes = Vec::with_capacity(entries.len());
            for (id, mut incoming) in entries {
                for pred in &mut incoming {
                    *pred = *index.get(pred)?;
                }
                let transfer = if id == to {
                    Transfer::Copy
                } else {
                    let (receiver, mask) = test(id);
                    Transfer::Consume(receiver, mask)
                };
                nodes.push((incoming, transfer));
            }
            plans.insert(src, Box::new(Plan::Graph(GraphPlan { nodes })));
        }
        chains.finish(&mut plans);
        Some(plans)
    }
}

#[cfg(test)]
mod tests;
