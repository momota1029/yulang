//! Snapshot the unfiltered region before the call planner trims it, and
//! the actual atoms left after sorting and deduplicating the row.
use super::*;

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
        let rows: Vec<_> = visited.iter().map(|&i| (i, &g.rows[i])).collect();
        let tails: Vec<_> = visited.iter().filter_map(|&i| Some((i, tails.get(&i)?))).collect();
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
            "⟨{row}, {root}, {rows:?}, {tails:?}, {forwarded:?}, {visited:?}, {ops:?}, {modes:?}⟩"
        );
        if let Some(pass) = g.replay.as_ref().and_then(|log| log.last.as_ref()) {
            lines.project(pass, view);
        } else {
            // No propagation is needed for a pure graph. An import or
            // removed operation here must not get a vacuous certificate.
            assert!(g.visible.is_empty());
            lines.insert(format!("Yulang.ProjectedFlow.check ⟨[], [], [], [], [], [], [], [], [], [], []⟩ [{view}] = true"));
        }
    });
}
