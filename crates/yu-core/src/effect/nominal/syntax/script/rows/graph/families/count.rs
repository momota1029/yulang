//! ScriptSuffix.Multiplicity. Count a row's possible requests up to
//! two before idempotent row union hides distinct evaluations. Each
//! increment travels down every outgoing edge once, even on cycles.
use super::*;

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
    operations: HashSet<(Id, Key)>,
    #[cfg(test)]
    pub(in super::super) witness: Option<(Key, Counts)>,
    #[cfg(test)]
    pub(in super::super) inputs: Vec<Vec<Id>>,
}

impl Projection {
    pub(in super::super) fn repeated(&self, row: Id, atoms: &[Atom]) -> Box<[usize]> {
        atoms
            .iter()
            .enumerate()
            .filter_map(|(index, a)| {
                let many = match a {
                    Atom::Return(..) => self.tails.get(row) == Some(&2),
                    Atom::Op(op) => self.operations.contains(&(row, (op.parent, op.op))),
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
        // propagate() can skip the transpose for a component that only
        // forwards unannotated callbacks.
        let mut edges;
        let next = if self.next.len() == self.rows.len() {
            &self.next
        } else {
            edges = vec![vec![]; self.rows.len()];
            for (to, before) in self.rows.iter().enumerate() {
                for &from in before {
                    edges[from].push(to);
                }
            }
            &edges
        };
        while let Some((i, n)) = pending.pop() {
            for &to in &next[i] {
                if self.duplicate_shot(i, to) {
                    continue;
                }
                let old = counts.values[to];
                if old == 2 {
                    continue;
                }
                // For addition each pulse contributes one. At a choice,
                // n is the new absolute bound for this particular arm.
                let new = if self.choices.contains(&to) {
                    old.max(n)
                } else {
                    old + 1
                };
                counts.increase(self, to, new, &mut pending);
            }
        }
        counts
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
        if let Some(family) = &self.families {
            let keys: HashSet<_> = family
                .requests
                .iter()
                .filter(|(_, q)| !q.consumed)
                .map(|(_, q)| q.key)
                .collect();
            #[cfg(test)]
            let single = keys.len() == 1;
            for key in keys {
                let counts = self.counts(self.emissions_of(&[key]));
                for (row, &n) in counts.values.iter().enumerate() {
                    if n == 2 {
                        result.operations.insert((row, key));
                    }
                }
                #[cfg(test)]
                if single {
                    result.witness = Some((key, counts));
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
        }
        result
    }

    fn emissions_of(&self, keys: &[Key]) -> Vec<u8> {
        let mut seeds = vec![0u8; self.rows.len()];
        for (i, op) in &self.operations {
            let key = (op.parent, op.op);
            if keys.binary_search(&key).is_ok() {
                seeds[*i] = if self.repeated_emissions.contains(&(*i, key)) {
                    2
                } else {
                    (seeds[*i] + 1).min(2)
                };
            }
        }
        seeds
    }

    // With no formal singled out, every open computation may supply
    // multiple requests. Do not erase the effect row on this evidence:
    // the bound is used only for the value flow of a resumed suffix.
    pub(super) fn occurrence_counts(&self, keys: &[Key], formal: Option<Id>) -> Counts {
        let mut seeds = self.emissions_of(keys);
        for &i in self.grants.keys().chain(self.exits.keys()) {
            if Some(i) != formal {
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
