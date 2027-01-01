//! Replay operations on their original row and key. The kernel reconstructs
//! the outgoing edges, exit history, grant lookups and first-visit numbers.
use super::*;

pub(super) fn pass(g: &Graph, order: &[(Id, Key)]) -> String {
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
    let log = g.replay.as_ref().unwrap();
    let writes = &log.writes;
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
        .flat_map(|(i, ops)| {
            ops.operations()
                .iter()
                .map(move |op| (i, (op.parent, op.op)))
        })
        .collect();
    let observed: Vec<_> = order
        .iter()
        .map(|&(i, k)| option(g.protected_exits(i, k)))
        .collect();
    let next = next(g);
    let pass = log.pass.borrow();
    let registrations: Vec<_> = log.registrations.iter().map(|r| r.render(g)).collect();
    let params: Vec<_> = g
        .parameters
        .iter()
        .map(|p| (arrow(p.arrow.witness(g)), p.direct, p.declared))
        .collect();
    let mut actions: Vec<_> = g
        .computations
        .iter()
        .map(|(&i, r)| (i, g.paths(r)))
        .collect();
    actions.sort_unstable();
    let mut observers: Vec<_> = g
        .handled
        .keys()
        .copied()
        .chain(
            g.families
                .iter()
                .flat_map(|f| f.arms.iter().filter_map(|arm| arm.action)),
        )
        .collect();
    observers.sort_unstable();
    observers.dedup();
    let roots: Vec<_> = g.members.iter().chain(&g.boundaries).copied().collect();
    let scans: Vec<_> = pass.scans.iter().collect();
    let calls: Vec<_> = pass.calls.iter().collect();
    let callbacks = pass.callbacks.as_deref().unwrap_or("[], [], []");
    let (history, latest) = writes.split_at(pass.previous);
    format!(
        "⟨{rows:?}, {next:?}, {handled:?}, {conversions:?}, {writes:?}, {cells:?}, [{grants}], {seeds:?}, {order:?}, {visible:?}, [{}]⟩ \
         ⟨[{}], {params:?}, {}, {:?}, {actions:?}, {:?}, {observers:?}, {roots:?}, {scans:?}, {calls:?}, {callbacks}, {:?}, {:?}, {history:?}, {latest:?}⟩",
        observed.join(", "),
        registrations.join(", "),
        ports::with_stages(g),
        forwarded(g),
        g.pure_rows,
        pass.interfaces,
        pass.bounds
    )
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

pub(super) fn next(g: &Graph) -> Vec<(Id, &[Id])> {
    g.next
        .iter()
        .map(|xs| xs.as_slice())
        .enumerate()
        .filter(|(_, xs)| !xs.is_empty())
        .collect()
}

pub(super) fn forwarded(g: &Graph) -> Vec<(Id, &[Id])> {
    let mut forwarded: Vec<_> = g.rows.transfers().collect();
    forwarded.sort_unstable();
    forwarded
}
