//! ScriptSuffix.Multiplicity. Count a row's possible requests up to
//! two before idempotent row union hides distinct evaluations. Each
//! increment travels down every outgoing edge once, even on cycles.
use super::*;
use std::borrow::Cow;

#[cfg(test)]
mod tests;

#[derive(Default, Clone)]
pub(in super::super) struct Counts {
    pub(in super::super) values: Vec<u8>,
    #[cfg(test)]
    pub(in super::super) steps: Vec<(Id, u8)>,
    #[cfg(test)]
    pub(in super::super) seeds: Vec<u8>,
}

#[derive(Clone, Default)]
pub(in super::super) struct Projection {
    tails: Vec<u8>,
    operations: rustc_hash::FxHashSet<(Id, Key)>,
    #[cfg(test)]
    pub(in super::super) witness: Option<(Key, Counts)>,
    #[cfg(test)]
    pub(in super::super) visit: Option<(Id, Id, Counts)>,
    #[cfg(test)]
    pub(in super::super) inputs: Vec<Vec<Id>>,
}

impl Projection {
    pub(in super::super) fn repeated(
        &self,
        row: Id,
        atoms: &[Atom],
        arms: Option<&[Id]>,
    ) -> Box<[usize]> {
        atoms
            .iter()
            .enumerate()
            .filter_map(|(index, a)| {
                let many = match a {
                    Atom::Return(..) => arms.is_none() && self.tails.get(row) == Some(&2),
                    Atom::Op(op, _) => arms
                        .unwrap_or(std::slice::from_ref(&row))
                        .iter()
                        .any(|&i| self.operations.contains(&(i, (op.parent, op.op)))),
                    Atom::Import(..) => false,
                };
                many.then_some(index)
            })
            .collect()
    }
}

impl Graph {
    fn counts(&self, seeds: Vec<u8>) -> Counts {
        let mut counts = Counts {
            values: vec![0; self.rows.len()],
            #[cfg(test)]
            steps: vec![],
            #[cfg(test)]
            seeds: seeds.clone(),
        };
        let mut pending = Vec::new();
        for (i, n) in seeds.into_iter().enumerate() {
            if n > 0 {
                counts.increase(self, i, n, &mut pending);
            }
        }
        counts.propagate(self, &self.count_edges(), &mut pending, |_| {});
        counts
    }

    // propagate() can skip the transpose for a component that only
    // forwards unannotated callbacks. Reconstruct it once per batch.
    pub(in super::super) fn count_edges(&self) -> Cow<'_, [Successors]> {
        if self.next.len() == self.rows.len() {
            Cow::Borrowed(&self.next)
        } else {
            Cow::Owned(self.route_successors())
        }
    }

    // Unknown parameters may later denote the same operation. Count
    // those uses together, independently of concrete operation keys.
    pub(in super::super) fn projected_counts(&self, tails: impl Iterator<Item = Id>) -> Projection {
        let mut result = Projection::default();
        let mut tails = tails.peekable();
        if tails.peek().is_some() {
            let mut seeds = vec![0; self.rows.len()];
            for i in tails {
                seeds[i] = 1;
            }
            result.tails = self.counts(seeds).values;
        }
        // A later handler can use even a monomorphic operation as
        // the trigger for an arm that emits a polymorphic request.
        if self.operations.is_empty() {
            return result;
        }
        let edges = self.count_edges();
        let mut sources = rustc_hash::FxHashMap::<Key, Successors>::default();
        for &(i, ref op) in self.operations.iter() {
            sources.entry((op.parent, op.op)).or_default().push(i);
        }
        let mut wave = Wave::new(self.rows.len());
        #[cfg(test)]
        let observed = self.families.as_ref().and_then(|family| {
            let mut requests = family
                .requests
                .iter()
                .filter(|(_, q)| !q.consumed)
                .map(|(_, q)| q.key);
            let key = requests.next()?;
            requests.all(|other| other == key).then_some(key)
        });
        for (key, starts) in sources {
            wave.solve(self, &edges, key, &starts);
            for &row in &wave.touched {
                if wave.counts.values[row] == 2 {
                    result.operations.insert((row, key));
                }
            }
            #[cfg(test)]
            if observed == Some(key) {
                result.visit = self.visit_witness();
                result.witness = Some((key, wave.counts.clone()));
                result.inputs = self
                    .rows
                    .iter()
                    .enumerate()
                    .map(|(i, xs)| {
                        xs.iter()
                            .copied()
                            .filter(|&from| !self.duplicate_shot(from, i))
                            .collect()
                    })
                    .collect();
            }
        }
        result
    }

    fn emissions_of(&self, keys: &[Key]) -> Vec<u8> {
        let mut seeds = vec![0u8; self.rows.len()];
        for (i, op) in self.operations.iter() {
            let key = (op.parent, op.op);
            if keys.binary_search(&key).is_ok() {
                self.add_emission(&mut seeds[*i], *i, key);
            }
        }
        seeds
    }

    fn add_emission(&self, seed: &mut u8, i: Id, key: Key) {
        *seed = if self.repeated_emissions.contains(&(i, key)) {
            2
        } else {
            (*seed + 1).min(2)
        };
    }

    // With no formal singled out, every open computation may supply
    // multiple requests. Do not erase the effect row on this evidence:
    // the bound is used only for the value flow of a resumed suffix.
    pub(super) fn occurrence_counts(&self, keys: &[Key], formal: Option<Id>) -> Counts {
        self.open_counts(keys, formal, |_| true)
    }

    pub(in super::super) fn visit_counts(&self, keys: &[Key], aliases: &HashSet<Id>) -> Counts {
        // A local forwarding slot gets all its requests from incoming
        // arguments. Only a public slot can receive more from a caller.
        self.open_counts(keys, None, |i| {
            !aliases.contains(&i) || self.exits.contains_key(&i)
        })
    }

    fn open_counts(&self, keys: &[Key], formal: Option<Id>, open: impl Fn(Id) -> bool) -> Counts {
        let mut seeds = self.emissions_of(keys);
        for &i in self.grants.keys().chain(self.exits.keys()) {
            if Some(i) != formal && open(i) {
                seeds[i] = 2;
            }
        }
        if let Some(i) = formal {
            seeds[i] = (seeds[i] + 1).min(2);
        }
        self.counts(seeds)
    }
}

impl Counts {
    fn propagate(
        &mut self,
        g: &Graph,
        next: &[Successors],
        pending: &mut Vec<(Id, u8)>,
        mut first: impl FnMut(Id),
    ) {
        while let Some((i, n)) = pending.pop() {
            for &to in &next[i] {
                if g.duplicate_shot(i, to) {
                    continue;
                }
                let old = self.values[to];
                if old == 2 {
                    continue;
                }
                if old == 0 {
                    first(to);
                }
                // For addition each pulse contributes one. At a choice,
                // n is the new absolute bound for this particular arm.
                let new = if g.choices.contains(&to) {
                    old.max(n)
                } else {
                    old + 1
                };
                self.increase(g, to, new, pending);
            }
        }
    }

    fn increase(&mut self, g: &Graph, row: Id, n: u8, pending: &mut Vec<(Id, u8)>) {
        let old = self.values[row];
        if n <= old {
            return;
        }
        let n = if g.repeated.contains(&row) { 2 } else { n };
        self.values[row] = n;
        #[cfg(test)]
        self.steps.push((row, n));
        for tick in old + 1..=n {
            pending.push((row, tick));
        }
    }
}

// Seed sites and zero-to-positive transitions are disjoint. Together
// they are exactly the rows to read and reset before the next key.
struct Wave {
    counts: Counts,
    touched: Vec<Id>,
    pending: Vec<(Id, u8)>,
}

impl Wave {
    fn new(rows: usize) -> Self {
        Self {
            counts: Counts {
                values: vec![0; rows],
                #[cfg(test)]
                steps: vec![],
                #[cfg(test)]
                seeds: vec![0; rows],
            },
            touched: Vec::new(),
            pending: Vec::new(),
        }
    }

    fn solve(&mut self, g: &Graph, edges: &[Successors], key: Key, starts: &[Id]) {
        let counts = &mut self.counts;
        #[cfg(test)]
        counts.steps.clear();
        for i in self.touched.drain(..) {
            counts.values[i] = 0;
            #[cfg(test)]
            {
                counts.seeds[i] = 0;
            }
        }
        // Collect all seeds before sending pulses, even at a choice.
        for &i in starts {
            if counts.values[i] == 0 {
                self.touched.push(i);
            }
            g.add_emission(&mut counts.values[i], i, key);
        }
        for &i in &self.touched {
            let seed = std::mem::take(&mut counts.values[i]);
            #[cfg(test)]
            {
                counts.seeds[i] = seed;
            }
            counts.increase(g, i, seed, &mut self.pending);
        }
        counts.propagate(g, edges, &mut self.pending, |i| self.touched.push(i));
    }
}
