//! Propagate whole rows across an already resolved block of calls.
//! Fresh.Effect.Block.snapshot_exact characterizes the least solution.
//! Both annotation checks and method selection use that same solution.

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
        while let Some((name, h)) = work.pop() {
            if let Some(users) = callers.get(&name) {
                for &caller in users {
                    if rows.get_mut(&caller).expect("indexed caller").insert(h) {
                        work.push((caller, h));
                    }
                }
            }
        }
        let result = Self { rows };
        for m in members {
            if let Some(allowed) = &m.annotation
                && result.parents(m.name).any(|p| !allowed.contains(&p))
            {
                return None;
            }
        }
        Some(result)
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
