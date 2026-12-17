//! Snapshot the unfiltered region before the call planner trims it, and
//! the actual atoms left after sorting and deduplicating the row.
use super::*;

pub(in super::super::super) fn project(
    g: &Graph,
    row: Id,
    root: Id,
    tails: &HashMap<Id, Vec<Id>>,
    visited: &[Id],
    atoms: &[Atom],
    paths: &HashMap<Id, Vec<Id>>,
) {
    REPORT.with_borrow_mut(|report| {
        let Some(lines) = report else { return };
        let rows: Vec<_> = visited.iter().map(|&i| (i, &g.rows[i])).collect();
        let tails: Vec<_> = visited.iter().filter_map(|&i| Some((i, tails.get(&i)?))).collect();
        let forwarded = raw::forwarded(g);
        let visible: Vec<_> = g.visible(row).iter().map(|op| (op.parent, op.op)).collect();
        let mut ops = Vec::new();
        let mut modes = Vec::new();
        for atom in atoms {
            match atom {
                Atom::Op(op, _) => ops.push((op.parent, op.op)),
                Atom::Return(i, mode, _, _) => modes.push((*i, *mode == Transport::Forward, &paths[i])),
                Atom::Import(..) => panic!("Boundary::row cannot introduce an import"),
            }
        }
        lines.insert(format!(
            "Yulang.SchemeRow.check {row} {root} {rows:?} {tails:?} {forwarded:?} {visited:?} {visible:?} {ops:?} {modes:?} = true"
        ));
    });
}

pub(in super::super) fn removed(
    g: &Graph,
    from: Id,
    to: Id,
    probes: &[(Key, Vec<Id>, bool)],
    removed: &[Key],
) {
    REPORT.with_borrow_mut(|report| {
        let Some(lines) = report else {return};
        let handled = raw::handled(g);
        let cells = raw::cells(g);
        let next = raw::next(g);
        let contracts = raw::contracts(g);
        lines.insert(format!(
            "Yulang.RemovedKeys.check {from} {to} {next:?} {handled:?} {cells:?} [{contracts}] {probes:?} {removed:?} = true"
        ));
    });
}
