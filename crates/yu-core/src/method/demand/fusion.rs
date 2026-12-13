//! One posting list per (role, arity, position, variable). For arity
//! one, connect each hit to a single representative. For higher arities,
//! accumulate the matching positions of neighboring components. Redirect
//! only the smaller component's incidences when joining two components.
use super::Demand;
use std::collections::{HashMap, HashSet};

pub(super) fn partition(reqs: &[(usize, u64)], ds: &[Demand]) -> Vec<usize> {
    let mut sets = Sets::new(reqs.len());
    let mut single = HashMap::new();
    let mut many: HashMap<_, Vec<usize>> = HashMap::new();
    for (i, &(site, role)) in reqs.iter().enumerate() {
        let inputs = &ds[site].inputs;
        match inputs.as_slice() {
            [] => {
                let first = *single.entry((role, None)).or_insert(i);
                sets.join(first, i);
            }
            [b] => {
                for v in b.vars() {
                    let first = *single.entry((role, Some(v))).or_insert(i);
                    sets.join(first, i);
                }
            }
            _ => {
                sets.arity[i] = inputs.len();
                for (k, b) in inputs.iter().enumerate() {
                    for v in b.vars() {
                        let list = many.entry((role, inputs.len(), k, v)).or_default();
                        if list.last() == Some(&i) {
                            continue;
                        }
                        for &j in list.iter() {
                            sets.mark(i, j, k, inputs.len());
                        }
                        list.push(i);
                    }
                }
            }
        }
    }
    while let Some((a, b)) = sets.ready.pop() {
        sets.join(a, b);
    }
    (0..reqs.len()).map(|i| sets.root(i)).collect()
}

type Matches = HashMap<usize, HashSet<usize>>;

struct Sets {
    parent: Vec<usize>,
    count: Vec<usize>,
    arity: Vec<usize>,
    partial: HashMap<usize, Matches>,
    ready: Vec<(usize, usize)>,
}

impl Sets {
    fn new(n: usize) -> Self {
        Self {
            parent: (0..n).collect(),
            count: vec![1; n],
            arity: vec![0; n],
            partial: HashMap::new(),
            ready: vec![],
        }
    }

    fn root(&mut self, mut x: usize) -> usize {
        while x != self.parent[x] {
            self.parent[x] = self.parent[self.parent[x]];
            x = self.parent[x];
        }
        x
    }

    fn mark(&mut self, a: usize, b: usize, k: usize, arity: usize) {
        let mask = self.partial.entry(a).or_default().entry(b).or_default();
        if mask.insert(k) {
            if mask.len() == arity {
                self.ready.push((a, b));
            }
            self.partial
                .entry(b)
                .or_default()
                .entry(a)
                .or_default()
                .insert(k);
        }
    }

    fn join(&mut self, a: usize, b: usize) {
        let (mut a, mut b) = (self.root(a), self.root(b));
        if a == b {
            return;
        }
        if self.count[a] < self.count[b] {
            std::mem::swap(&mut a, &mut b);
        }
        self.count[a] += self.count[b];
        self.parent[b] = a;
        let Some(links) = self.partial.remove(&b) else {
            return;
        };
        for (other, mask) in links {
            self.partial.get_mut(&other).unwrap().remove(&b);
            if other != a {
                for k in mask {
                    self.mark(a, other, k, self.arity[other]);
                }
            }
        }
    }
}
