//! Replay operations on their original row and key. The kernel reconstructs
//! the outgoing edges, exit history, grant lookups and first-visit numbers.
use super::*;

pub(super) fn propagation(lines: &mut BTreeSet<String>, g: &Graph, order: &[(Id, Key)]) {
    let rows: Vec<_> = g
        .rows
        .iter()
        .enumerate()
        .filter(|(_, xs)| !xs.is_empty())
        .collect();
    let handled = handled(g);
    let mut conversions: Vec<_> = g
        .conversions
        .iter()
        .map(|(&t, (i, op))| (t, (*i, (op.parent, op.op))))
        .collect();
    conversions.sort_unstable();
    let writes = &g.exit_writes;
    let cells = cells(g);
    let grants = contracts(g);
    let seeds: Vec<_> = g
        .operations
        .iter()
        .map(|(i, op)| (*i, (op.parent, op.op)))
        .collect();
    let visible: Vec<_> = g
        .visible
        .iter()
        .enumerate()
        .flat_map(|(i, ops)| ops.iter().map(move |op| (i, (op.parent, op.op))))
        .collect();
    let observed: Vec<_> = order
        .iter()
        .map(|&(i, k)| option(g.protected_exits(i, k)))
        .collect();
    lines.insert(format!(
        "Yulang.PropagationReplay.check {rows:?} {handled:?} {conversions:?} {writes:?} {cells:?} [{}] {seeds:?} {order:?} {visible:?} [{}] = true",
        grants, observed.join(", ")
    ));
}

pub(super) fn contracts(g: &Graph) -> String {
    let mut contracts = Vec::new();
    for map in [&g.grants, &g.opened] {
        let mut grants: Vec<_> = map.iter().collect();
        grants.sort_unstable_by_key(|&(&i, _)| i);
        for (&row, grant) in grants {
            let allowed = match &grant.permission {
                Permission::Hidden => "some []".to_string(),
                Permission::Glob => "none".to_string(),
                Permission::Only(ids) => format!("some {ids:?}"),
            };
            contracts.push(format!("({row}, {allowed})"));
        }
    }
    contracts.join(", ")
}

pub(super) fn handled(g: &Graph) -> Vec<(Id, Key)> {
    let mut handled: Vec<_> = g
        .handled
        .iter()
        .flat_map(|(&i, keys)| keys.iter().map(move |&k| (i, k)))
        .collect();
    handled.sort_unstable();
    handled
}

pub(super) fn cells(g: &Graph) -> Vec<(Id, &Vec<Id>, &Vec<Id>)> {
    let mut cells: Vec<_> = g
        .exits
        .iter()
        .map(|(&src, exit)| (src, &exit.targets, &exit.outer))
        .collect();
    cells.sort_unstable();
    cells
}

pub(super) fn next(g: &Graph) -> Vec<(Id, &Vec<Id>)> {
    g.next
        .iter()
        .enumerate()
        .filter(|(_, xs)| !xs.is_empty())
        .collect()
}

pub(super) fn forwarded(g: &Graph) -> Vec<(Id, &Vec<Id>)> {
    let mut forwarded: Vec<_> = g.forwarded.iter().map(|(&i, xs)| (i, xs)).collect();
    forwarded.sort_unstable();
    forwarded
}
