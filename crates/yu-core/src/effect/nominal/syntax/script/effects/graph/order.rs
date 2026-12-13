//! Fresh.ScriptOrder. A row forgets PCs at a call or resume. For each
//! remaining occurrence, retain the operations that can precede it.
//! Membership is tested only against another visible send at that PC.
use super::*;

#[derive(Clone, Default)]
pub(in super::super) enum Before {
    #[default]
    Empty,
    From(Rc<HashSet<usize>>),
    Any,
}

impl Before {
    pub(super) fn has(&self, operation: usize) -> bool {
        match self {
            Self::Any => true,
            Self::Empty => false,
            Self::From(set) => set.contains(&operation),
        }
    }

    fn insert(&mut self, op: usize) {
        match self {
            Self::Any => (),
            Self::Empty => *self = Self::From(Rc::new(HashSet::from([op]))),
            Self::From(set) => {
                Rc::make_mut(set).insert(op);
            }
        }
    }

    pub(in super::super) fn include(&mut self, other: &Self) {
        match (&mut *self, other) {
            (Self::Any, _) | (_, Self::Empty) => (),
            (Self::From(a), Self::From(b)) => {
                if !Rc::ptr_eq(a, b) {
                    Rc::make_mut(a).extend(b.iter().copied());
                }
            }
            _ => *self = other.clone(),
        }
    }
}

impl Graph {
    // All members of one component share the effects of each recursive
    // call. Split the common seed set off once per graph. A path into a
    // recursive call permits its source before *every* member's requests.
    pub(in super::super) fn collapse(
        &self,
        sends: &[Occurrence],
        calls: &[usize],
        before_call: &mut Before,
    ) -> Vec<Before> {
        let mut prior = vec![Before::Empty; sends.len()];
        if matches!(before_call, Before::Any) {
            return prior;
        }
        if !calls.is_empty() {
            let live = self.possible(calls.iter().copied());
            if calls.iter().any(|pc| live[pc - self.owner]) {
                *before_call = Before::Any;
                return prior;
            }
            for (p, q) in prior.iter_mut().zip(sends) {
                if live[q.pc - self.owner] {
                    *p = Before::Any;
                }
            }
        }

        let mut sites = HashMap::<usize, Vec<usize>>::new();
        for q in sends {
            sites.entry(q.operation).or_default().push(q.pc);
        }
        let mut seeded = vec![false; self.edges.len()];
        for (op, mut pcs) in sites {
            // Seed each outgoing edge at most once, even with distinct
            // port or packet constraints at the same site.
            pcs.retain(|pc| !std::mem::replace(&mut seeded[pc - self.owner], true));
            let live = self.possible(pcs.iter().copied());
            if calls.iter().any(|pc| live[pc - self.owner]) {
                before_call.insert(op);
            } else {
                let within = Origin::following(sends, op, |pc| seeded[pc - self.owner]);
                for ((p, q), later) in prior.iter_mut().zip(sends).zip(within) {
                    let i = q.pc - self.owner;
                    if live[i] || later {
                        p.insert(op);
                    }
                }
            }
            for pc in pcs {
                seeded[pc - self.owner] = false;
            }
        }
        prior
    }

    // A collapsed component has no active child cut. Retain all
    // transfers that could occur inside a summarized instruction.
    pub(super) fn possible(&self, pcs: impl IntoIterator<Item = usize>) -> Vec<bool> {
        let mut seeds = Vec::new();
        for pc in pcs {
            seeds.extend_from_slice(&self.edges[pc - self.owner]);
            if let Some(gates) = self.gates.get(&pc) {
                seeds.extend(gates.iter().map(|&(_, arm)| arm));
            }
        }
        self.reach(seeds)
    }

    pub(super) fn successors(&self, pcs: impl IntoIterator<Item = usize>) -> Vec<bool> {
        self.reach(
            pcs.into_iter()
                .flat_map(|pc| self.edges[pc - self.owner].iter().copied())
                .collect(),
        )
    }
}
