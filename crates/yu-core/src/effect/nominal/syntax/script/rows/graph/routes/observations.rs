//! Replay the boundary decisions against the graph at the time of the visit.
use super::*;
use crate::recursive::branch::handlers::observations::REPORT;
use std::collections::BTreeSet;

pub(in super::super) mod application;
pub(super) mod callbacks;
pub(super) mod formals;
pub(in super::super) mod ports;
mod raw;
pub(in super::super) mod scc;
pub(in super::super) mod scheme;

type Triple = (Id, Id, Id);

fn arrow(a: Arrow) -> Triple {
    (a.input, a.output, a.latent)
}

fn option<T: std::fmt::Debug>(value: Option<T>) -> String {
    value.map_or_else(|| "none".into(), |x| format!("some {x:?}"))
}

type Attempt = (Id, Vec<Id>, Vec<Id>, bool);
type Scan = (Vec<Id>, Vec<Triple>);
type Interface = (Id, Vec<Id>, Vec<Id>, Vec<Id>, Vec<Attempt>);
type Bound = (Triple, Vec<Id>, Scan, Scan, Vec<Attempt>);

#[derive(Default, Clone)]
pub(in super::super) struct Replay {
    registrations: Vec<ports::Registration>,
    writes: Vec<Attempt>,
    last: Option<Rc<str>>,
    original: Option<Rc<[Predecessors]>>,
    pub(in super::super) scalar_reads: Option<Rc<scc::Pass>>,
    pub(in super::super) row_reads: Option<Rc<scc::Pass>>,
    pass: std::cell::RefCell<Pass>,
}

#[derive(Default, Clone)]
struct Pass {
    previous: usize,
    interfaces: Vec<Interface>,
    bounds: Vec<Bound>,
    worklist: bool,
    scans: BTreeSet<(Id, bool, Vec<Id>, Vec<Triple>)>,
    calls: BTreeSet<(Id, Vec<Id>, Vec<Id>, bool)>,
    callbacks: Option<String>,
}

pub(super) fn begin(g: &mut Graph) {
    if REPORT.with_borrow(Option::is_some) {
        let replay = g.replay.get_or_insert_default();
        *replay.pass.get_mut() = Pass {
            previous: replay.writes.len(),
            ..Pass::default()
        };
    }
}

pub(super) fn parameter(g: &mut Graph, a: Stage, outer: &[Id]) {
    let a = a.witness(g);
    if let Some(log) = &mut g.replay {
        let pass = log.pass.get_mut();
        pass.worklist = false;
        pass.bounds.push((
            arrow(a),
            outer.to_vec(),
            Scan::default(),
            Scan::default(),
            vec![],
        ));
    }
}

pub(super) fn attempt(
    g: &mut Graph,
    src: Id,
    outer: &[Id],
    order: &[Id],
    targets: &[Id],
    accepted: bool,
) {
    if let Some(log) = &mut g.replay {
        let pass = log.pass.get_mut();
        let attempts = match pass.bounds.last_mut() {
            Some(bound) => &mut bound.4,
            None => &mut pass.interfaces.last_mut().unwrap().4,
        };
        attempts.push((src, order.to_vec(), targets.to_vec(), accepted));
        log.writes
            .push((src, targets.to_vec(), outer.to_vec(), accepted));
    }
}

pub(super) fn called(g: &Graph, src: Id, results: &HashSet<Id>, order: &[Id], hit: bool) {
    if let Some(log) = &g.replay {
        let mut results: Vec<_> = results.iter().copied().collect();
        results.sort_unstable();
        log.pass
            .borrow_mut()
            .calls
            .insert((src, results, order.to_vec(), hit));
    }
}

// Intern (row, operation) by first visit. An unseen successor is one
// past the table: if the corresponding edge is live, closure must fail.
pub(super) fn propagation(g: &mut Graph, order: &[(Id, Key)]) {
    REPORT.with_borrow_mut(|report| {
        let Some(lines) = report else { return };
        let log = g.replay.as_ref().unwrap();
        {
            let pass = log.pass.borrow();
            lines.cover("registration", !log.registrations.is_empty());
            lines.cover("interface", !pass.interfaces.is_empty());
            lines.cover(
                "callback",
                pass.callbacks.is_some() && !pass.bounds.is_empty(),
            );
            lines.cover("value", pass.scans.iter().any(|s| s.1));
            lines.cover("head", pass.scans.iter().any(|s| !s.1));
            lines.cover("called", !pass.calls.is_empty());
            lines.cover(
                "cut",
                log.writes[pass.previous..]
                    .iter()
                    .any(|w| w.3 && !w.2.is_empty()),
            );
        }
        let key = lines.pass(raw::pass(g, order));
        g.replay.as_mut().unwrap().last = Some(key);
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
            for op in ops.operations() {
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

pub(in super::super) fn bypass(
    g: &Graph,
    key: Key,
    sources: &[Id],
    to: Id,
    skip: impl Fn(Id) -> bool,
    visits: &[Id],
    direct: bool,
) {
    REPORT.with_borrow_mut(|r| {
        let Some(lines) = r else {return};
        let consumers: Vec<_> = (0..g.rows.len()).filter(|&i|skip(i)).collect();
        lines.cover("direct emission", direct);
        lines.cover("gated emission", !direct);
        lines.insert(format!(
            "Yulang.BypassSearch.check {:?} {:?} {:?} [{}] {key:?} {sources:?} {to} {consumers:?} {visits:?} {direct} = true",
            raw::next(g), raw::handled(g), raw::cells(g), raw::contracts(g)
        ));
    });
}
