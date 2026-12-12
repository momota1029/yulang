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
    with_probes(exports, body, |s| available(exports, &[s]), client)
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
        |partial| available(exports, partial),
        |candidate| {
            let local = client(candidate)?;
            let witness = solve(exports, candidate)?;
            Some((local, witness))
        },
    )?;
    Some((route, local, witness))
}

/// Decide prefixes without fixing any ambient assignment for later calls.
pub fn available(exports: &Table<impl Scheme>, route: &[Entry]) -> bool {
    exports.is_satisfiable(demands(route))
}

/// Keep the shared assignment for a complete candidate. Compiling its
/// code does not require traversing any of the captured types.
pub fn solve(exports: &Table<impl Scheme>, route: &[Entry]) -> Option<Solution> {
    exports.prepare(demands(route))
}

fn demands(route: &[Entry]) -> impl Iterator<Item = Demand> {
    let base = |s| match s {
        Scalar::Int => Base::Int,
        Scalar::Bool => Base::Bool,
    };
    route.iter().map(move |s| {
        let (target, input, output) = s.parts();
        Demand {
            target,
            input: base(input),
            output: base(output),
        }
    })
}
