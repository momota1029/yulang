//! Replay the boundary decisions against the graph at the time of the visit.
use super::*;
use crate::recursive::branch::handlers::observations::REPORT;
use std::collections::BTreeSet;

pub(super) fn cut(
    g: &Graph,
    src: Id,
    outputs: &[Id],
    listeners: Option<&HashSet<Id>>,
    order: &[Id],
    targets: &[Id],
    accepted: bool,
) {
    REPORT.with_borrow_mut(|report| {
        let Some(lines) = report else { return };
        let next = edges(g, order);
        let stop = listeners.is_some();
        let mut observers = Vec::new();
        if let Some(listeners) = listeners {
            observers.extend(g.handled.keys().chain(listeners).copied());
            observers.sort_unstable();
            observers.dedup();
        }
        lines.insert(format!(
            "Yulang.BoundaryCut.check {next:?} {src} {outputs:?} {observers:?} {order:?} {targets:?} {stop} {accepted} = true"
        ));
    });
}

pub(super) fn called(g: &Graph, src: Id, results: &HashSet<Id>, order: &[Id], called: bool) {
    REPORT.with_borrow_mut(|report| {
        let Some(lines) = report else { return };
        let next = edges(g, order);
        // The edge witnessing a call can lead to an unvisited row.
        // Include the forwarding sources of every destination, even on early return.
        let destinations: BTreeSet<_> = next.iter().flat_map(|(_, tos)| *tos).collect();
        let forwarded: Vec<_> = destinations
            .into_iter()
            .filter_map(|to| g.forwarded.get(to).map(|sources| (to, sources)))
            .collect();
        let mut results: Vec<_> = results.iter().copied().collect();
        results.sort_unstable();
        lines.insert(format!(
            "Yulang.BoundaryCut.checkCalled {next:?} {forwarded:?} {src} {results:?} {order:?} {called} = true"
        ));
    });
}

fn edges<'a>(g: &'a Graph, order: &[Id]) -> Vec<(Id, &'a [Id])> {
    order.iter().map(|&i| (i, g.next[i].as_slice())).collect()
}
