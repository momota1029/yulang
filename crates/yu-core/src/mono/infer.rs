//! Connect scalar prediction and backtracking to actual interval
//! constraints. The caller supplies the remaining local client check.

use super::{
    Entry, Scalar,
    predict::{self, Statement},
};
use crate::interval::{
    Base, Solution,
    exports::{Demand, Scheme, Table},
};

pub fn select<W>(
    exports: &Table<impl Scheme>,
    body: &[Statement],
    client: impl FnMut(&[Entry]) -> Option<W>,
) -> Option<(Vec<Entry>, W, Solution)> {
    with_probes(exports, body, |s| solve(exports, &[s]).is_some(), client)
}

pub(super) fn with_probes<W>(
    exports: &Table<impl Scheme>,
    body: &[Statement],
    singleton: impl FnMut(Entry) -> bool,
    mut client: impl FnMut(&[Entry]) -> Option<W>,
) -> Option<(Vec<Entry>, W, Solution)> {
    let (route, (local, witness)) = predict::select(
        body,
        singleton,
        |partial| solve(exports, partial).is_some(),
        |candidate| {
            let local = client(candidate)?;
            let witness = solve(exports, candidate)?;
            Some((local, witness))
        },
    )?;
    Some((route, local, witness))
}

/// One assignment is shared by all ambient variables in this query.
/// The prefix check never fixes the assignment for later calls.
pub fn solve(exports: &Table<impl Scheme>, route: &[Entry]) -> Option<Solution> {
    let base = |s| match s {
        Scalar::Int => Base::Int,
        Scalar::Bool => Base::Bool,
    };
    exports.solve(route.iter().map(|s| {
        let (target, input, output) = s.parts();
        Demand {
            target,
            input: base(input),
            output: base(output),
        }
    }))
}
