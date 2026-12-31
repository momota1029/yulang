use super::*;
use std::cell::Cell;

thread_local! {
    pub(super) static ELIDED: Cell<usize> = const { Cell::new(0) };
}

#[test]
fn ordinary_first_calls_use_the_interface() {
    let lib = Prelude::standard().unwrap();
    for expr in ["id 1", "id(1)", "id: 1"] {
        ELIDED.set(0);
        let source = format!("our id x = x\nmy result = {expr}\nsay: result");
        lib.check_at(source.into(), None, true).unwrap();
        assert!(ELIDED.get() > 0, "{expr}");
    }
}

#[test]
fn preserve_late_arrows_equal_offsets_and_forks() {
    let mut g = Graph::default();
    let late = g.port();
    let input = g.port();
    let output = g.port();
    let stage = |latent| Arrow {
        input,
        output,
        latent,
    };
    let rows: Vec<_> = (0..6).map(|_| g.row()).collect();
    for &r in &rows[1..3] {
        g.direct_stage(stage(r));
    }
    let live = g.arrow(input, output, rows[3]);
    g.direct_stage(stage(rows[4]));
    g.install_arrow(late, stage(rows[0]));
    assert_eq!(g.logical_id(late), 0);
    assert_eq!(g.logical_id(live), 5);
    assert_eq!(g.structural_budget(), TREE_LIMIT + 4 * 7);
    let mut copy = g.snapshot();
    copy.direct_stage(stage(rows[5]));
    let read = |g: &Graph| g.all_arrows().map(|a| a.latent).collect::<Vec<_>>();
    assert_eq!(read(&g), rows[..5]);
    assert_eq!(read(&copy), rows);
    assert_eq!(g.structural_budget() + 4, copy.structural_budget());
}

#[test]
fn hash_walk_and_budget_match_a_graph_with_real_roots() {
    let (mut g, mut full) = (Graph::default(), Graph::default());
    let mut old = vec![];
    let latent = g.row();
    assert_eq!(full.row(), latent);
    for i in 0..192 {
        if i > 8 && i % 3 == 0 {
            for _ in 0..(i % 5) {
                g.direct_stage(Arrow {
                    input: 0,
                    output: 1,
                    latent,
                });
                full.arrow(0, 1, latent);
            }
        }
        assert_eq!(g.port(), i);
        old.push(full.port());
        assert_eq!(g.logical_id(i), old[i]);
        for key in [i, i / 2, 0] {
            g.insert_join(key);
            full.insert_join(old[key]);
            if i % 2 == 0 {
                g.insert_list(key, i);
                full.insert_list(old[key], old[i]);
            } else {
                assert_eq!(
                    old[g.list_or_insert(key, i)],
                    full.list_or_insert(old[key], old[i])
                );
            }
        }
        assert!(
            g.ordered_items()
                .map(|&k| old[k])
                .eq(full.lists.values().copied())
        );
        assert!(
            g.ordered_joins()
                .map(|k| old[k])
                .eq(full.covariant_joins.iter().copied())
        );
        assert_eq!(g.structural_budget(), full.structural_budget());
    }
}

#[test]
fn pending_call_and_list_layout_belong_to_their_own_graph() {
    let mut buffers = Buffers::default();
    let (mut copy, f) = buffers.use_for(Graph::default(), |g| {
        let input = g.port();
        let output = g.port();
        let latent = g.row();
        let f = g.direct_stage(Arrow {
            input,
            output,
            latent,
        });
        let list = g.port();
        g.insert_list(list, input);
        g.insert_join(list);
        let copy = g.snapshot();
        g.insert_list(list, output);
        g.insert_join(input);
        assert!(g.ordered_items().copied().eq([output]));
        (copy, f)
    });
    buffers.use_for(Graph::default(), |g| {
        assert!(!g.has_direct());
        assert_eq!(g.structural_budget(), TREE_LIMIT);
        assert_eq!(g.ordered_items().count(), 0);
        let output = g.port();
        let input = g.port();
        let latent = g.row();
        let next = g.direct_stage(Arrow {
            input,
            output,
            latent,
        });
        assert_eq!(next.callable(g).input, input);
    });
    let old = f.callable(&mut copy);
    assert_eq!(old.input, 0);
    assert_eq!(old.output, 1);
    assert!(copy.ordered_items().copied().eq([old.input]));
    assert!(copy.ordered_joins().eq([2]));
}
