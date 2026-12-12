//! Propagate whole rows across calls. Fresh.Effect.Block.snapshot_exact
//! characterizes the least solution for each fixed set of edges.

use super::{Direct, Scope, Selection, Target};
use serde::Deserialize;
use std::collections::{HashMap, HashSet};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Deserialize)]
pub enum Head {
    Known(u64),
    Tail(u64),
}

#[derive(Debug, Deserialize)]
pub struct Member {
    pub name: u64,
    /// Local visible parents and symbolic tails before propagation.
    pub heads: Vec<Head>,
    pub calls: Vec<u64>,
    pub annotation: Option<HashSet<u64>>,
}

pub struct Snapshot {
    rows: HashMap<u64, HashSet<Head>>,
}

impl Snapshot {
    /// A head enters the work list at most once per member. Recursion
    /// cannot produce any effect without a seed. A tail is not a seed
    /// for a concrete effect with the same number.
    pub fn finish(members: &[Member]) -> Option<Self> {
        let mut graph = Propagation::new(members);
        graph.settle(|_, _| {});
        let result = graph.freeze();
        result.valid(members).then_some(result)
    }

    pub(super) fn valid(&self, members: &[Member]) -> bool {
        members.iter().all(|m| {
            m.annotation
                .as_ref()
                .is_none_or(|allowed| self.parents(m.name).all(|p| allowed.contains(&p)))
        })
    }

    pub fn heads(&self, owner: u64) -> impl Iterator<Item = Head> + '_ {
        self.rows.get(&owner).into_iter().flatten().copied()
    }

    fn parents(&self, owner: u64) -> impl Iterator<Item = u64> + '_ {
        self.heads(owner).filter_map(|h| match h {
            Head::Known(p) => Some(p),
            Head::Tail(_) => None,
        })
    }

    /// Resolve a dot on the computation returned by `producer`.
    pub fn resolve(
        &self,
        producer: u64,
        scope: &Scope,
        name: u64,
        receiver: Option<&[Direct]>,
    ) -> Selection<Target> {
        scope.resolve(name, receiver, self.parents(producer))
    }
}

/// Monotone whole-row propagation, shared by closed blocks and §5.8b.
/// An added edge must receive old facts as well as future arrivals.
pub(super) struct Propagation {
    callers: HashMap<u64, Vec<u64>>,
    rows: HashMap<u64, HashSet<Head>>,
    work: Vec<(u64, Head)>,
}

impl Propagation {
    pub(super) fn new(members: &[Member]) -> Self {
        let mut callers: HashMap<u64, Vec<u64>> = HashMap::new();
        let mut rows = HashMap::<u64, HashSet<Head>>::new();
        let mut work = Vec::new();
        for m in members {
            for &callee in &m.calls {
                callers.entry(callee).or_default().push(m.name);
            }
            let heads = rows.entry(m.name).or_default();
            for &h in &m.heads {
                if heads.insert(h) {
                    work.push((m.name, h));
                }
            }
        }
        Self {
            callers,
            rows,
            work,
        }
    }

    pub(super) fn connect(&mut self, caller: u64, callee: u64) {
        if caller == callee {
            return;
        }
        self.callers.entry(callee).or_default().push(caller);
        self.rows.entry(caller).or_default();
        let [Some(from), Some(into)] = self.rows.get_disjoint_mut([&callee, &caller]) else {
            return;
        };
        for &h in from.iter() {
            if into.insert(h) {
                self.work.push((caller, h));
            }
        }
    }

    pub(super) fn settle(&mut self, mut observe: impl FnMut(u64, u64)) {
        while let Some((name, h)) = self.work.pop() {
            if let Head::Known(parent) = h {
                observe(name, parent);
            }
            if let Some(users) = self.callers.get(&name) {
                for &caller in users {
                    if self
                        .rows
                        .get_mut(&caller)
                        .expect("indexed caller")
                        .insert(h)
                    {
                        self.work.push((caller, h));
                    }
                }
            }
        }
    }

    pub(super) fn freeze(self) -> Snapshot {
        Snapshot { rows: self.rows }
    }
}
