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

struct Edge {
    pred: Id,
    dst: Id,
    prev: usize,
}

impl Pending {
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
        // Keep segments in the order used by individual projection. A
        // linked list per predecessor lets us traverse them forwards
        // without distributing each edge to every upstream origin.
        sites.sort_unstable();
        let mut walk = self.walk.borrow_mut();
        let mut work = Vec::new();
        walk.head.resize(g.rows.len(), Id::MAX);
        for &i in sites.iter().chain(origins).chain([&to]) {
            walk.head[i] = Id::MAX;
        }
        let mut edges = Vec::new();
        for dst in std::iter::once(to).chain(sites.into_iter().filter(|&id| id != to)) {
            walk.begin(g);
            work.extend_from_slice(&g.rows[dst]);
            while let Some(i) = work.pop() {
                if !walk.first(i) {
                    continue;
                }
                if i != to {
                    if self.consumers.contains_key(&i) {
                        if !self.through.live(i) {
                            continue;
                        }
                    } else if !self.tails.contains_key(&i) {
                        work.extend_from_slice(&g.rows[i]);
                        continue;
                    }
                }
                let prev = std::mem::replace(&mut walk.head[i], edges.len());
                edges.push(Edge { pred: i, dst, prev });
            }
        }

        let mut plans = HashMap::with_capacity(origins.len());
        let mut chains = ChainBuilder::default();
        let mut path = Vec::new();
        let mut trace = Vec::new();
        let mut suffixes = HashMap::new();
        walk.index.resize(g.rows.len(), Id::MAX);
        for &src in origins {
            let mask = g
                .contract(src)
                .map_or(&Permission::Hidden, |a| &a.permission);
            let test = |id| (self.consumers[&id], mask.intersect(&g.calls[&id].1));
            let mut linear = true;
            let mut dynamic = false;
            let mut suffix = None;
            trace.clear();
            work.push(src);
            walk.begin(g);
            while let Some(i) = work.pop() {
                if !walk.first(i) {
                    continue;
                }
                dynamic |= self.consumers.contains_key(&i);
                if linear
                    && i != src
                    && i != to
                    && let Some(&head) = suffixes.get(&(i, mask))
                {
                    suffix = Some(head);
                    break;
                }
                let mut j = walk.head[i];
                while j != Id::MAX {
                    let edge = &edges[j];
                    if edge.prev != Id::MAX || i == to {
                        linear = false;
                    }
                    #[cfg(test)]
                    {
                        walk.traced += 1;
                    }
                    trace.push(j);
                    work.push(edge.dst);
                    j = edge.prev;
                }
            }
            if let Some(head) = suffix {
                // The last destination is already the cached test.
                path.clear();
                path.extend(trace.iter().rev().skip(1).map(|&j| edges[j].dst));
                chains.attach(src, head, &path, mask, &mut suffixes, test);
                continue;
            }
            if !dynamic {
                continue;
            }
            trace.sort_unstable();
            let pending = Pending(
                trace
                    .iter()
                    .map(|&j| (edges[j].dst, edges[j].pred))
                    .collect(),
            );
            if pending.chain(to, src, &mut walk.index, &mut path) {
                chains.attach(src, 0, &path, mask, &mut suffixes, test);
                continue;
            }
            let entries = pending.grouped(to);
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
        #[cfg(test)]
        {
            drop(walk);
            super::observations::batch(self, g, to, origins, &plans);
        }
        Some(plans)
    }
}

#[cfg(test)]
mod tests;
