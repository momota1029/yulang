//! Symbolic scalar projections with fixed edges and capture cuts.
//! Negative scans can append names outside the visited region.
use super::*;

mod trie;

// Direct reads of these roots cost at most two edges per request.
fn shallow(g: &Graph, root: Id) -> bool {
    let inputs = &g.before[root];
    inputs.len() <= 2 && inputs.iter().all(|&i| g.before[i].is_empty())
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
                    |i| &g.before[i],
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
            let earliest = ranks.read(root, |i| &g.before[i], rank, |a, b| *a = (*a).min(b));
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

    pub(super) fn reader<'a, 'g>(&'a self, g: &'g Graph) -> Reader<'a, 'g> {
        Reader {
            env: self,
            series: Series::new(g),
        }
    }
}

pub(super) struct Reader<'a, 'g> {
    pub(super) env: &'a Boundary,
    pub(super) series: Series<'g>,
}

// Only scalar state survives a structural scan. A new series is
// required across renaming (folds::group) or a change of captures.
pub(super) struct Series<'g> {
    pub(super) g: &'g Graph,
    walked: bool,
    batch: Option<Box<Batch>>,
}

impl<'g> Series<'g> {
    pub(super) fn new(g: &'g Graph) -> Self {
        Self {
            g,
            walked: false,
            batch: None,
        }
    }

    // ProjectionSupport.Valid.add_name. Even a previously unnamed
    // predecessor can change a result stored at a different root.
    pub(super) fn adding_name(&mut self, root: Id) {
        if self.batch.as_ref().is_some_and(|b| b.cones.contains(root)) {
            self.batch = None;
            self.walked = false;
        }
    }

    pub(super) fn read(&mut self, env: &Boundary, i: Id, pos: bool) -> Ty {
        let g = self.g;
        let mut reader = Reader {
            env,
            series: std::mem::replace(self, Self::new(g)),
        };
        let ty = reader.read(i, pos);
        *self = reader.series;
        ty
    }
}

impl Reader<'_, '_> {
    pub(super) fn scalar(&mut self, i: Id) -> (Vec<Id>, Bound) {
        let (env, g) = (self.env, self.series.g);
        let root = g.value_root(i);
        // Most small signatures have no shared paths. Defer allocation
        // until a second nontrivial request in this series.
        if shallow(g, root) || !std::mem::replace(&mut self.series.walked, true) {
            return env.scalar(g, i);
        }
        let got = self
            .series
            .batch
            .get_or_insert_default()
            .project(env, g, root);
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
                    &g.before[i]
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
