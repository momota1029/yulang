//! Snapshot the unfiltered region before the call planner trims it, and
//! the actual atoms left after sorting and deduplicating the row.
use super::*;

/// Keep the original input lists across SCC condensation. Only rows need
/// to be saved: forwarding never runs on the condensed row identifiers.
pub(in super::super::super) fn snapshot(g: &mut Graph) {
    if REPORT.with_borrow(Option::is_some) {
        g.replay.get_or_insert_default().original =
            Some(g.rows.iter().map(Predecessors::from_slice).collect());
    }
}

#[derive(Default)]
pub(in super::super::super) struct Evidence {
    pub(in super::super) order: Vec<Id>,
    pub(in super::super) probes: Vec<(Key, Vec<Id>, bool)>,
}

pub(in super::super::super) fn project(
    g: &Graph,
    row: Id,
    root: Id,
    tails: &HashMap<Id, Vec<Id>>,
    visited: &[Id],
    atoms: &[Atom],
    paths: &HashMap<Id, Evidence>,
) {
    REPORT.with_borrow_mut(|report| {
        let Some(lines) = report else { return };
        lines.cover("row", true);
        let rows: Vec<_> = visited.iter().map(|&i| (i, &g.rows[i])).collect();
        let mut tails: Vec<_> = tails.iter().map(|(&i, xs)| (i, xs)).collect();
        tails.sort_unstable_by_key(|&(i, _)| i);
        let original = g.replay.as_ref().and_then(|r| r.original.as_deref());
        let mut order = Vec::new();
        let inputs = |i: Id| original.map_or(&g.rows[i], |rs| &rs[i]);
        visit(row, inputs, |i| order.push(i));
        let forwarded = raw::forwarded(g);
        let mut ops = Vec::new();
        let mut modes = Vec::new();
        for atom in atoms {
            match atom {
                Atom::Op(op, _) => ops.push((op.parent, op.op)),
                Atom::Return(i, mode, removed, _) => {
                    let proof = &paths[i];
                    modes.push((*i, *mode == Transport::Forward, &proof.order, &proof.probes, removed))
                }
                Atom::Import(..) => panic!("Boundary::row cannot introduce an import"),
            }
        }
        let view = format!(
            "⟨{row}, {root}, {rows:?}, {tails:?}, {forwarded:?}, {visited:?}, {order:?}, {ops:?}, {modes:?}⟩"
        );
        lines.cover("subtraction", paths.values().any(|x| !x.probes.is_empty()));
        if let Some(pass) = g.replay.as_ref().and_then(|log| log.last.as_ref()) {
            lines.cover("projection", !modes.is_empty());
            lines.cover("condensed", row != root && !modes.is_empty());
            lines.project(pass, view);
        } else {
            // No propagation is needed for a pure graph. An import or
            // removed operation here must not get a vacuous certificate.
            lines.cover("idle condensation", row != root && !modes.is_empty());
            assert!(g.visible.is_empty() && g.operations.is_empty());
            assert!(g.grants.is_empty() && g.opened.is_empty() && g.families.is_none());
            // Serialize the very relation used by visit. When no SCC
            // snapshot was needed, the original rows are still live.
            let len = original.map_or(g.rows.len(), |rs| rs.len());
            let incoming: Vec<_> = (0..len)
                .map(|i| (i, inputs(i)))
                .filter(|(_, xs)| !xs.is_empty())
                .collect();
            lines.insert(format!("Yulang.ProjectedFlow.idle {incoming:?} {view} = true"));
        }
    });
}
