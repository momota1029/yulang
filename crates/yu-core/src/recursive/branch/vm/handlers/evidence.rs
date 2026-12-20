//! OrderedLoops.pass_eq. Carry only the first matching clause index.
//! It never identifies a live activation, grants visibility or changes
//! the order in which frames are visited.
use super::{Clause, Op, Send};
use rustc_hash::FxHashMap;

#[derive(Clone, Copy)]
pub(crate) struct Evidence {
    owner: usize,
    clause: usize,
}

// Collect the latest enclosing candidate while checking the instructions.
// An expired or shadowed hint can simply be forgotten. In particular,
// there is no need to restore a stack of hints across nested handlers.
#[derive(Default)]
pub(in super::super) struct Candidates(FxHashMap<usize, (usize, Evidence)>);

impl Candidates {
    pub(in super::super) fn record(&mut self, pc: usize, op: &mut Op) {
        match op {
            Op::Enter(h) if h.clauses.len() > 1 => {
                for (clause, arm) in h.clauses.iter().enumerate().rev() {
                    self.0
                        .insert(arm.operation, (h.after, Evidence { owner: pc, clause }));
                }
            }
            Op::Perform(q) => {
                q.evidence = self
                    .0
                    .get(&q.operation)
                    .filter(|(after, _)| pc < *after)
                    .map(|(_, hint)| *hint);
            }
            _ => (),
        }
    }
}

impl Send {
    // Called only after the dynamic visibility check. A failed pattern
    // starts strictly after its arm, even when the operation is repeated.
    pub(super) fn visible_clause<'a>(
        &self,
        owner: usize,
        clauses: &'a [Clause],
        start: usize,
    ) -> Option<(usize, &'a Clause)> {
        if start == 0
            && let Some(hint) = self.evidence
            && hint.owner == owner
            && let Some(arm) = clauses.get(hint.clause)
            && arm.operation == self.operation
        {
            return Some((hint.clause, arm));
        }
        clauses
            .iter()
            .enumerate()
            .skip(start)
            .find(|(_, a)| a.operation == self.operation)
    }
}
