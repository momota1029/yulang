//! Resolve one simultaneous wave at a time. A new method edge can
//! merge components, so only components with no path to an unfinished
//! site may retain their schemes across waves.
use super::{
    Error, Resolved, Stats,
    graph::{self, Components},
    lower::{Call, Group},
    scheme::{self, Captures, Shared, View},
};
use crate::interval::{Term::Hole, exports::Table};
use crate::method::{Selection, select};
use crate::mono::assemble::Pick;

pub(super) fn run(mut group: Group) -> Result<Resolved, Error> {
    let captures = Captures::new(&group.captures);
    let mut saved: Vec<_> = (0..group.names.len()).map(|_| None).collect();
    let mut stats = Stats::default();
    let mut plan = Vec::with_capacity(group.pending.len());
    let required = loop {
        let c = graph::partition(&group.edges, group.pending.iter().map(|s| s.caller));
        for (id, ids) in c.members.iter().enumerate() {
            if c.safe[id] && saved[ids[0]].is_none() {
                View::build(&group, ids, &c.index, &saved, &captures)
                    .save(&group, ids, &mut saved, &captures)
                    .ok_or(Error::InconsistentComponent(group.names[ids[0]]))?;
                stats.saved_components += 1;
            }
        }
        if group.pending.is_empty() {
            // Built.isolated: every component passed generalization.
            // With no shared variables these witnesses already coexist.
            if captures.names.is_empty() {
                break Vec::new();
            }
            break scheme::required(&saved, &c.members);
        }
        stats.rounds += 1;
        let selected = probe(&group, &c, &saved, &captures, &mut stats);
        #[cfg(test)]
        graph::replay::selected(&selected);
        let before = plan.len();
        for (site, pick) in std::mem::take(&mut group.pending).into_iter().zip(selected) {
            if let Some(j) = pick {
                let i = site.caller;
                group.edges[i].push(j);
                group.calls[i].push(Call {
                    target: j,
                    arg: Hole(site.dot.slot),
                    result: group.names[i],
                });
                plan.push(Pick {
                    caller: group.names[i],
                    dot: site.dot,
                    target: group.names[j],
                });
            } else {
                group.pending.push(site);
            }
        }
        if plan.len() == before {
            let s = &group.pending[0];
            return Err(Error::Unresolved {
                caller: group.names[s.caller],
                producer: s.dot.producer,
                key: s.dot.key.clone(),
                slot: s.dot.slot,
            });
        }
    };
    let signatures = group
        .names
        .into_iter()
        .zip(saved)
        .map(|(i, s)| (i, s.expect("all components safe without pending sites")))
        .collect();
    let exports = Table {
        required,
        signatures,
        invariant: vec![],
    };
    if !exports.required.is_empty() && !exports.is_satisfiable([]) {
        return Err(Error::InconsistentCaptures);
    }
    Ok(Resolved {
        captures: captures.names,
        drafts: group.drafts,
        plan,
        stats,
        exports,
    })
}

fn probe(
    group: &Group,
    c: &Components,
    saved: &[Option<Shared>],
    captures: &Captures,
    stats: &mut Stats,
) -> Vec<Option<usize>> {
    // Compute per component, but commit edges in source order.
    let mut sites = vec![Vec::new(); c.members.len()];
    for (pos, site) in group.pending.iter().enumerate() {
        sites[c.index[site.caller]].push(pos);
    }
    let mut selected = vec![None; group.pending.len()];
    for (ids, positions) in c.members.iter().zip(sites) {
        if positions.is_empty() {
            continue;
        }
        let view = View::build(group, ids, &c.index, saved, captures);
        let heads = view.heads();
        stats.graphs += 1;
        for pos in positions {
            let dot = &group.pending[pos].dot;
            let Some(labels) = heads.get(&dot.slot) else {
                continue;
            };
            let viable = group
                .registry
                .get(&dot.key)
                .into_iter()
                .flatten()
                .filter(|(owner, _)| labels.contains(owner.as_str()));
            if let Selection::Unique((_, target)) = select(viable) {
                selected[pos] = Some(*target);
            }
        }
    }
    selected
}
