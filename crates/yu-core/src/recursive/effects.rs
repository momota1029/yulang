//! The unary effect-call fragment of Fresh.Effect.Dot.Feedback.publish.
//! The caller supplies row constraints and prior tier matches. The
//! ordinary scalar machine cannot execute arbitrary effect handlers.

use crate::interval::{Solution, Term};
use crate::method::block::Member;
use crate::method::feedback::{self, Resolution, Site, Watch};
use crate::method::{Selection, Target};
use crate::mono::{Entry, assemble::Dot};

use super::{Definitions, Error, Resolved, Stats, lower, resolve};

pub struct Inferred {
    pub methods: Resolution,
    values: Resolved,
}

impl Inferred {
    pub fn solve(&self, route: &[Entry]) -> Option<Solution> {
        self.values.solve(route)
    }

    /// Value inference only. See methods.rounds for the row solver.
    pub fn stats(&self) -> Stats {
        self.values.stats()
    }
}

#[derive(Debug, PartialEq, Eq)]
pub enum Failure {
    Value(Error),
    OtherTier {
        caller: u64,
        dot: Dot,
        answer: Selection<Target>,
    },
    Annotation,
}

impl Definitions {
    /// All unresolved dots must select effect methods for this fragment.
    /// For mixed groups, feedback::resolve also returns the pending tiers.
    pub fn infer_effects<'a>(
        &self,
        rows: &[Member],
        mut site: impl FnMut(u64, &Dot) -> Site<'a>,
    ) -> Result<Inferred, Failure> {
        let (mut group, ids) = lower::indexed(self).map_err(Failure::Value)?;
        // Scalar drafts have no representation for handling an effect.
        group.drafts = Vec::new();
        let pending = std::mem::take(&mut group.pending);
        let watches: Vec<_> = pending
            .iter()
            .map(|s| {
                let caller = group.names[s.caller];
                Watch {
                    caller,
                    producer: s.dot.producer,
                    site: site(caller, &s.dot),
                }
            })
            .collect();
        let methods = feedback::resolve(rows, &watches);
        if !methods.annotations_valid {
            return Err(Failure::Annotation);
        }
        for (s, &answer) in pending.into_iter().zip(&methods.answers) {
            let caller = group.names[s.caller];
            let Selection::Unique(Target::Effect(_, target)) = answer else {
                return Err(Failure::OtherTier {
                    caller,
                    dot: s.dot,
                    answer,
                });
            };
            let &j = ids
                .get(&target)
                .ok_or(Failure::Value(Error::MissingTarget { caller, target }))?;
            // The producer call already constrains the intermediate slot.
            // Add the second arrow even for a method with an empty result row.
            group.edges[s.caller].push(j);
            group.calls[s.caller].push(lower::Call {
                target: j,
                arg: Term::Hole(s.dot.slot),
                result: caller,
            });
        }
        // No speculative publication. Partition once, on the final graph.
        let values = resolve::run(group).map_err(Failure::Value)?;
        Ok(Inferred { methods, values })
    }
}
