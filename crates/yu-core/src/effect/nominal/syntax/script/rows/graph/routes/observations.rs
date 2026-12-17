//! Replay the boundary decisions against the graph at the time of the visit.
use super::*;
use crate::recursive::branch::handlers::observations::REPORT;
use std::collections::BTreeSet;

pub(super) mod callbacks;
pub(super) mod ports;
mod raw;
pub(in super::super) mod scheme;

type Triple = (Id, Id, Id);

fn arrow(a: Arrow) -> Triple {
    (a.input, a.output, a.latent)
}

fn option<T: std::fmt::Debug>(value: Option<T>) -> String {
    value.map_or_else(|| "none".into(), |x| format!("some {x:?}"))
}

pub(super) fn cut(
    g: &mut Graph,
    src: Id,
    outputs: &[Id],
    boundary: Option<(&HashSet<Id>, &[Id])>,
    order: &[Id],
    targets: &[Id],
    accepted: bool,
) {
    REPORT.with_borrow_mut(|report| {
        let Some(lines) = report else { return };
        let outer = boundary.map_or(&[][..], |(_, grants)| grants);
        // A later pass (e.g. after discovering a handler family) can
        // reuse the same exit table. Preserve the history across passes.
        g.exit_writes.push((src, targets.to_vec(), outer.to_vec(), accepted));
        let next = edges(g, order);
        let stop = boundary.is_some();
        let mut observers = Vec::new();
        if let Some((listeners, _)) = boundary {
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
        callbacks::call(src, &results, order, called);
        lines.insert(format!(
            "Yulang.BoundaryCut.checkCalled {next:?} {forwarded:?} {src} {results:?} {order:?} {called} = true"
        ));
    });
}

fn edges<'a>(g: &'a Graph, order: &[Id]) -> Vec<(Id, &'a [Id])> {
    order.iter().map(|&i| (i, g.next[i].as_slice())).collect()
}

// Intern (row, operation) by first visit. An unseen successor is one
// past the table: if the corresponding edge is live, closure must fail.
pub(super) fn propagation(g: &Graph, order: &[(Id, Key)]) {
    REPORT.with_borrow_mut(|report| {
        let Some(lines) = report else { return };
        // Check the supplied adjacency against the original inclusion
        // constraints, including edges which no operation visits.
        let declared: BTreeSet<_> = g
            .rows
            .iter()
            .enumerate()
            .flat_map(|(to, inputs)| inputs.iter().map(move |&from| (from, to)))
            .collect();
        let exported: BTreeSet<_> = g
            .next
            .iter()
            .enumerate()
            .flat_map(|(from, outputs)| outputs.iter().map(move |&to| (from, to)))
            .collect();
        assert_eq!(declared, exported);
        raw::propagation(lines, g, order);
        let indices: HashMap<_, _> = order
            .iter()
            .copied()
            .enumerate()
            .map(|(i, stamp)| (stamp, i))
            .collect();
        let id = |row: Id, k: Key| indices.get(&(row, k)).copied().unwrap_or(order.len());
        let seeds: Vec<_> = g
            .operations
            .iter()
            .map(|(i, op)| id(*i, (op.parent, op.op)))
            .collect();
        let mut visible = Vec::new();
        for (i, ops) in g.visible.iter().enumerate() {
            for op in ops {
                visible.push(id(i, (op.parent, op.op)));
            }
        }
        let mut table = Vec::new();
        for &(i, k) in order {
            let handled = g.handled.get(&i).is_some_and(|ops| ops.contains(&k));
            let exit = g.exits.get(&i).map_or_else(
                || "none".to_string(),
                |exit| {
                    let grant = |row, default| {
                        g.contract(row)
                            .map_or(default, |m| m.permission.allows(k.0))
                    };
                    let inner = grant(i, !exit.outer.is_empty());
                    let outer: Vec<_> = exit.outer.iter().map(|&r| grant(r, false)).collect();
                    let targets: Vec<_> = exit.targets.iter().map(|&j| id(j, k)).collect();
                    format!("some ({inner}, {outer:?}, {targets:?})")
                },
            );
            let next: Vec<_> = g.next[i].iter().map(|&j| id(j, k)).collect();
            let conversion = g.conversions.get(&(i, k)).map_or_else(
                || "none".to_string(),
                |(j, op)| format!("some {}", id(*j, (op.parent, op.op))),
            );
            table.push(format!("({handled}, {exit}, {next:?}, {conversion})"));
        }
        lines.insert(format!(
            "Yulang.RowPropagation.check [{}] {seeds:?} {visible:?} = true",
            table.join(", ")
        ));
    });
}
