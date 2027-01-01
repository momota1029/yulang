//! Repeat the accounting of a strict tail-call cycle. The arithmetic
//! batch supplies whole periods only. Follow handles the remaining hops.
use super::*;

impl<const TRACE: bool> Machine<'_, TRACE> {
    pub(super) fn cycles(
        &self,
        path: &mut Path,
        edges: &[(u32, usize, Edge)],
        repeats: usize,
    ) -> Option<()> {
        #[cfg(test)]
        {
            path.trace.batched = repeats * edges.len();
        }
        if matches!(path.guards.history, History::Exact) {
            path.guards.history = History::Cycle;
        }
        for left in (0..repeats).rev() {
            let root = path.root;
            let cost = path.extra;
            let count = path.guards.count;
            let mut first = None;
            for &(id, slot, edge) in edges {
                self.hop(path, id, slot, CallMode { tail: true, edge }, 1)?;
                if first.is_none() && path.frame.local.1 != 0 {
                    first = Some(path.guards.runs.len() - 1);
                }
            }
            // The initial root can differ from the one carried around
            // the loop. Only a period that preserves its root repeats
            // the exact same charges on every subsequent traversal.
            if left == 0 || path.root != root {
                continue;
            }
            let runs = &mut path.guards.runs;
            let added = (path.guards.count - count).checked_mul(left)?;
            if let Some(i) = first
                && matches!(path.guards.history, History::Cycle)
            {
                let last = runs.len() - 1;
                if i == last {
                    runs[i].1 = runs[i].1.checked_add(added)?;
                } else {
                    // Count changes inside a period and at its seam.
                    // If the exact run list fits, build it in order.
                    let growth = last - i + usize::from(runs[i].0.grant != runs[last].0.grant);
                    if growth.checked_mul(left)? <= RUN_LIMIT - runs.len() {
                        continue;
                    }
                    path.guards.history = History::CountOnly;
                }
            }
            let charge = (path.extra - cost).checked_mul(left)?;
            path.extra = path.extra.checked_add(charge)?;
            path.frame.cost = path.frame.cost.checked_add(charge)?;
            path.frame.boundaries = path.frame.boundaries.checked_add(added)?;
            path.guards.count = path.guards.count.checked_add(added)?;
            path.frame.local.0 = path.frame.local.0.checked_add(added)?;
            path.trace.calls = path
                .trace
                .calls
                .checked_add(edges.len().checked_mul(left)?)?;
            break;
        }
        (self.used.checked_add(path.extra)? <= self.depth).then_some(())
    }
}

#[test]
fn cycles_account_for_the_initial_root_and_the_guard_seam() {
    // Only the call metadata is needed. Stop before executing any code.
    let (_, mut p) = Prelude::standard()
        .unwrap()
        .compile_cps_at("my add a b c = a+b+c\nsay: add 1 2 3".into(), None)
        .unwrap();
    let id = p.0.functions.iter().position(|f| f.arity == 3).unwrap();
    let f = &mut p.0.functions[id];
    f.depth = Depth::Shared;
    let a = f.grants;
    p.0.permissions[a..a + 3].clone_from_slice(&[
        Permission::Hidden,
        Permission::Hidden,
        Permission::Glob,
    ]);
    let id = id as u32;
    let edge = |slot| (id, slot, Edge::Ordinary);
    let cases = [
        ([edge(0), (id, 1, Edge::Invoke), edge(0), edge(2)], 3),
        ([edge(0), (id, 0, Edge::Invoke), edge(2), edge(2)], 2),
        ([edge(2), (id, 2, Edge::Invoke), edge(2), edge(2)], 0),
    ];
    execute_with::<true>(&p.0, 50, &mut Report::default(), None, true, |m| {
        for (edges, guards) in cases {
            for n in [1, 2, 15, 16, 48, 49] {
                let mut path = Path {
                    root: None,
                    frame: Return {
                        pc: 0,
                        width: 1,
                        root: 0,
                        cost: 0,
                        boundaries: 0,
                        local: (0, 0),
                    },
                    extra: 0,
                    guards: Guards::default(),
                    trace: Counts::default(),
                };
                let ok = m.cycles(&mut path, &edges, n);
                // One initial charge, then one Invoke per period.
                assert_eq!(ok.is_some(), n <= 48);
                assert_eq!((path.extra, path.frame.cost), (n + 1, n + 1));
                assert_eq!((path.root, path.frame.root), (Some(id), id));
                assert_eq!(path.trace.calls, n * 4);
                assert_eq!(path.guards.count, n * guards);
                assert_eq!(path.frame.boundaries, n * guards);
                assert_eq!(path.frame.local, (n * guards + 1, 0));
                // A B A | A B A merges only at the seam.
                let omitted = matches!(path.guards.history, History::CountOnly);
                assert_eq!(omitted, guards == 3 && n >= 16);
                if !omitted {
                    let mut expected = Vec::new();
                    for _ in 0..n {
                        for (_, slot, _) in edges {
                            if slot != 2 {
                                expected.push(a + slot);
                            }
                        }
                    }
                    let mut seen = 0;
                    for (t, len) in &path.guards.runs {
                        assert!(t.edge == Crossing::Guard(seen + 1));
                        assert!(expected[seen..seen + len].iter().all(|&g| g == t.grant));
                        seen += len;
                    }
                    assert_eq!(seen, expected.len());
                }
            }
        }
        false
    })
    .unwrap();
}
