//! Track request classes and variable classes separately. A complete
//! match joins two requests, identifying their corresponding centers.
//! This can make more input positions match, including in other roles.
use super::Demand;
use std::collections::{HashMap, HashSet};
use variables::{Position, Variables};

mod variables;

pub(super) fn partition(reqs: &[(usize, u64)], ds: &[Demand]) -> Vec<usize> {
    let mut sets = Sets::new(reqs.len());
    let mut vars = Variables::default();
    let mut nullary = HashMap::new();
    let mut outputs = Outputs::default();
    let mut pending = Vec::new();

    for (i, &(site, role)) in reqs.iter().enumerate() {
        let d = &ds[site];
        let arity = d.inputs.len();
        sets.arity[i] = arity;
        if arity == 0
            && let Some(prev) = nullary.insert(role, i)
        {
            sets.ready.push((prev, i));
        }
        for (k, b) in d.inputs.iter().enumerate() {
            for v in b.vars() {
                vars.post(v, Position { role, arity, k }, i, &mut sets);
            }
        }
        // Prerequisites inherit only positional arguments.
        if role == d.role && !d.outputs.is_empty() {
            let row = outputs.entry(i).or_default();
            for (name, b) in &d.outputs {
                if let Some(prev) = row.insert(*name, b.center) {
                    pending.push((prev, b.center));
                }
            }
        }
    }

    for (x, y) in pending {
        vars.equate(x, y, &mut sets);
    }
    while let Some((x, y)) = sets.ready.pop() {
        let Some((a, b)) = sets.join(x, y) else {
            continue;
        };
        let left = &ds[reqs[a].0];
        let right = &ds[reqs[b].0];
        for (x, y) in left.inputs.iter().zip(&right.inputs) {
            vars.equate(x.center, y.center, &mut sets);
        }
        if let Some(mut from) = outputs.remove(&b) {
            let row = outputs.entry(a).or_default();
            if from.len() > row.len() {
                std::mem::swap(row, &mut from);
            }
            for (name, v) in from {
                if let Some(prev) = row.insert(name, v) {
                    vars.equate(prev, v, &mut sets);
                }
            }
        }
    }
    (0..reqs.len()).map(|i| sets.root(i)).collect()
}

type Outputs = HashMap<usize, HashMap<u64, u64>>;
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

    fn hit(&mut self, x: usize, y: usize, pos: Position) {
        let (a, b) = (self.root(x), self.root(y));
        if a != b {
            if pos.arity == 1 {
                self.ready.push((a, b));
            } else {
                self.mark(a, b, pos.k, pos.arity);
            }
        }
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

    fn join(&mut self, a: usize, b: usize) -> Option<(usize, usize)> {
        let (mut a, mut b) = (self.root(a), self.root(b));
        if a == b {
            return None;
        }
        if self.count[a] < self.count[b] {
            std::mem::swap(&mut a, &mut b);
        }
        self.count[a] += self.count[b];
        self.parent[b] = a;
        let Some(links) = self.partial.remove(&b) else {
            return Some((a, b));
        };
        for (other, mask) in links {
            self.partial.get_mut(&other).unwrap().remove(&b);
            if other != a {
                for k in mask {
                    self.mark(a, other, k, self.arity[other]);
                }
            }
        }
        Some((a, b))
    }
}
