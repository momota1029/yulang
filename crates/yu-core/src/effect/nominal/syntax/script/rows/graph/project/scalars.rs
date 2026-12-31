//! Symbolic scalar projections within a single immutable boundary.
//! CarrierShare.selected_eq fixes names first. ScalarShare.reuse_exact
//! then shares the unions of the resulting variable buckets.
use super::*;

mod trie;

// Direct reads of these roots cost at most two edges per request.
fn shallow(g: &Graph, root: Id) -> bool {
    let inputs = &g.ports[root].before;
    inputs.len() <= 2 && inputs.iter().all(|&i| g.ports[i].before.is_empty())
}

impl Boundary {
    pub(super) fn name_carriers(&mut self, g: &Graph) {
        let roots = || {
            g.operators.iter().filter_map(|&(carrier, _, op)| {
                (op != Arithmetic::Div).then(|| (g.value_root(carrier), carrier))
            })
        };
        if roots().nth(1).is_none() || roots().all(|(root, _)| shallow(g, root)) {
            for (root, carrier) in roots() {
                let mut found = false;
                visit(
                    root,
                    |i| &g.ports[i].before,
                    |i| found |= self.values.contains_key(&i),
                );
                if !found {
                    self.add_carrier(root, carrier);
                }
            }
            return;
        }

        // Every earlier root either got a name or already reaches one.
        // Thus it suffices to find the earliest reachable candidate.
        let mut first = PortMap::default();
        let mut absent = 1;
        for (root, _) in roots() {
            first.entry(root).or_insert(absent);
            absent += 1;
        }
        let mut ranks = Cones::default();
        let rank = |i| {
            if self.values.contains_key(&i) {
                0
            } else {
                first.get(&i).copied().unwrap_or(absent)
            }
        };
        let mut selected = Vec::new();
        for (pos, (root, carrier)) in roots().enumerate() {
            let earliest = ranks.read(root, |i| &g.ports[i].before, rank, |a, b| *a = (*a).min(b));
            if earliest == pos + 1 {
                selected.push((root, carrier));
            }
        }
        for (root, carrier) in selected {
            self.add_carrier(root, carrier);
        }
    }

    fn add_carrier(&mut self, root: Id, carrier: Id) {
        #[cfg(test)]
        self.sources.entry(root).or_default().push(carrier);
        self.values.entry(root).or_default().push(carrier);
    }

    pub(super) fn reader<'a>(&'a self, g: &'a Graph) -> Reader<'a> {
        Reader {
            env: self,
            g,
            walked: false,
            batch: None,
        }
    }
}

pub(super) struct Reader<'a> {
    pub(super) env: &'a Boundary,
    pub(super) g: &'a Graph,
    walked: bool,
    batch: Option<Box<Batch>>,
}

impl Reader<'_> {
    pub(super) fn scalar(&mut self, i: Id) -> (Vec<Id>, Bound) {
        let (env, g) = (self.env, self.g);
        let root = g.value_root(i);
        // Most small signatures have no shared paths. Defer allocation
        // until a second nontrivial request in this immutable batch.
        if shallow(g, root) || !std::mem::replace(&mut self.walked, true) {
            return env.scalar(g, i);
        }
        let got = self.batch.get_or_insert_default().project(env, g, root);
        // Preserve the ordered traversal certificates and compare the
        // actual answer with the independent traversal on every test read.
        #[cfg(test)]
        assert_eq!(got, env.scalar(g, i));
        got
    }
}

#[derive(Default)]
struct Batch {
    cones: Cones<(u64, Terms, Bound)>,
    slots: smallvec::SmallVec<[Id; 4]>,
    unions: Vec<(Terms, Terms)>,
    sharing: trie::Sharing,
}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
enum Terms {
    #[default]
    Empty,
    Bucket(Id),
    Union(usize),
}

impl Batch {
    fn project(&mut self, env: &Boundary, g: &Graph, root: Id) -> (Vec<Id>, Bound) {
        let (word, terms, lower) = self.cones.read(
            root,
            |i| {
                if env
                    .captures
                    .as_ref()
                    .is_some_and(|stops| stops.contains(&i))
                {
                    &[]
                } else {
                    &g.ports[i].before
                }
            },
            |i| {
                // Bound the whole inline expansion to 64 variable IDs.
                // A many-to-one renaming can otherwise hide an arbitrarily
                // large bucket behind a single bit.
                let (word, terms) = match env.values.get(&i).map(Vec::as_slice) {
                    None | Some([]) => (0, Terms::Empty),
                    Some(ids) if ids.len() <= 64 - self.slots.len() => {
                        let start = self.slots.len();
                        self.slots.extend_from_slice(ids);
                        let mask = (u64::MAX >> (64 - ids.len())) << start;
                        (mask, Terms::Empty)
                    }
                    Some(_) => (0, Terms::Bucket(i)),
                };
                (word, terms, Bound::NEVER.join(g.ports[i].lower))
            },
            |(word, terms, lower), (mask, other, bound)| {
                *word |= mask;
                *lower = lower.join(bound);
                *terms = match (*terms, other) {
                    (Terms::Empty, x) | (x, Terms::Empty) => x,
                    (x, y) if x == y => x,
                    pair => {
                        let id = self.unions.len();
                        self.unions.push(pair);
                        Terms::Union(id)
                    }
                };
            },
        );
        (self.variables(env, word, terms), lower)
    }

    fn variables(&mut self, env: &Boundary, mut word: u64, root: Terms) -> Vec<Id> {
        let mut vars = Vec::with_capacity(word.count_ones() as usize);
        while word != 0 {
            vars.push(self.slots[word.trailing_zeros() as usize]);
            word &= word - 1;
        }
        vars.sort_unstable();
        vars.dedup();
        if root == Terms::Empty {
            return vars;
        }
        if let Some(ids) = self.sharing.read(env, &self.unions, root, &vars) {
            return ids;
        }
        self.expand(env, root, &mut vars);
        vars.sort_unstable();
        vars.dedup();
        vars
    }

    // Direct read for a single request or after the sharing budget
    // is exhausted. A diamond may have exponentially many paths.
    fn expand(&self, env: &Boundary, root: Terms, vars: &mut Vec<Id>) {
        let mut joins = VisitMarks::default();
        let mut buckets = VisitMarks::default();
        let mut todo = smallvec::SmallVec::<[Terms; 4]>::new();
        todo.push(root);
        while let Some(term) = todo.pop() {
            match term {
                Terms::Bucket(i) if buckets.insert(i) => vars.extend_from_slice(&env.values[&i]),
                Terms::Union(i) if joins.insert(i) => {
                    let (x, y) = self.unions[i];
                    todo.extend([x, y]);
                }
                _ => {}
            }
        }
    }
}

#[cfg(test)]
mod tests;
