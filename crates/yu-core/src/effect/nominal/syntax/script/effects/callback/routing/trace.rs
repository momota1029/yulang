//! Check the permissions of every tag and every outgoing edge, including
//! alternatives never selected by the examples. The test-only order is
//! data, not evidence: TransferBudget.verify checks each strict decrease.
use super::*;
use crate::recursive::branch::handlers::observations::{REPORT, SelectTrace};
use std::cmp::Reverse;

fn mask(p: &Permission) -> String {
    match p {
        Permission::Glob => ".glob".into(),
        Permission::Hidden => ".hidden".into(),
        Permission::Only(xs) => format!("(.only {xs:?})"),
    }
}

pub(super) fn observe(
    plan: &Plan,
    ports: &[Input<'_>],
    roots: &[usize],
) -> BTreeMap<usize, BTreeMap<usize, SelectTrace>> {
    REPORT.with_borrow_mut(|report| {
        let Some(report) = report else {
            return BTreeMap::new();
        };
        let mut slots = BTreeMap::new();
        let mut entries = Vec::new();
        let mut ranks = Vec::new();
        for item in &plan.items {
            assert!(slots.insert(item.slot, item.tag).is_none());
            let p = item.callback.window.mask.as_ref();
            entries.push(format!("⟨{}, {}, {}⟩", item.tag, item.origin, mask(p)));
            let remaining = match p {
                Permission::Glob => (2, 0),
                Permission::Only(keys) => (1, keys.len()),
                Permission::Hidden => (0, 0),
            };
            // A mask shrinks, or the same mask acquires more value checks.
            ranks.push((remaining, Reverse(item.callback.checks.len()), item.tag));
        }
        ranks.sort_unstable();
        let order: Vec<_> = ranks.iter().map(|x| x.2).collect();
        let mut nodes = Vec::new();
        let mut edges = Vec::new();
        let mut indices = Vec::new();
        for (dst, p) in ports.iter().enumerate() {
            let tags: Vec<_> = p.states.iter().map(|&s| plan.items[s].tag).collect();
            nodes.push(format!("({dst}, {tags:?})"));
            for (&src, cases) in &p.cases {
                let mut choices: Vec<_> =
                    cases.iter().map(|&(t, slot)| (t, slots[&slot])).collect();
                choices.sort_unstable();
                indices.push((dst, src));
                edges.push(format!(
                    "⟨{src}, {dst}, {}, {choices:?}⟩",
                    mask(&p.initial.boundary())
                ));
            }
        }
        let group = report.group(format!(
            "Yulang.TransferAudit.check ⟨[{}], [{}], [{}]⟩ {order:?}",
            nodes.join(", "),
            entries.join(", "),
            edges.join(", ")
        ));
        let mut result = BTreeMap::<_, BTreeMap<_, _>>::new();
        for (index, (dst, src)) in indices.into_iter().enumerate() {
            result.entry(dst).or_default().insert(
                roots[src],
                SelectTrace {
                    group: group.clone(),
                    index,
                },
            );
        }
        result
    })
}
