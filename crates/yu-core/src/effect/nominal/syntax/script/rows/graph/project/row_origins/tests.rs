use super::*;

fn op(n: u64) -> Operation {
    Operation {
        parent: 1,
        op: n,
        name: n.to_string().into(),
    }
}

#[test]
fn each_row_keeps_the_first_label_for_a_key_when_paths_merge() {
    let mut g = Graph::default();
    let [a, b, c, d, e] = std::array::from_fn(|_| g.row());
    for (from, to) in [(a, c), (b, c), (c, d), (d, c), (a, e)] {
        g.include(from, to);
    }
    let alias = Operation {
        name: "other".into(),
        ..op(0)
    };
    g.emit(op(0), a);
    g.emit(alias.clone(), b);
    g.emit(op(1), b);
    g.emit(op(2), d);
    g.propagate();
    assert_eq!(g.visible(a), [op(0)]);
    assert_eq!(g.visible(b), [alias, op(1)]);
    assert_eq!(g.visible(c), [op(0), op(1), op(2)]);
    assert_eq!(g.visible(d), g.visible(c));
    assert_eq!(g.visible(e), [op(0)]);
}

#[test]
fn visible_operations_use_the_requested_row_even_without_tails() {
    let mut g = Graph::default();
    for _ in 0..3 {
        g.row();
    }
    g.include(0, 1);
    g.row_roots = vec![0, 1, 1];
    use routes::Visible;
    g.visible = vec![
        Visible::Empty,
        Visible::One(Rc::new(op(0))),
        Visible::Several(vec![op(2), op(1), op(2)]),
    ];
    let env = Boundary::default();
    assert_eq!(
        env.row(&g, 2),
        [Atom::Op(op(1), None), Atom::Op(op(2), None)]
    );
    assert!(!env.tail_reads.borrow().walked);
}

#[test]
fn a_consumer_alone_cannot_make_an_operation_or_tail() {
    let mut g = Graph::default();
    for _ in 0..6 {
        g.row();
    }
    g.calls.insert(2, (0, Permission::Glob));
    g.include(1, 2);
    g.include(2, 3);
    g.include(0, 4);
    g.emit(op(1), 5);
    g.propagate();
    let mut env = Boundary::default();
    env.add_tail(&g, 0);
    env.correlate(&g);
    assert!(!env.consumers.is_empty());
    assert_eq!(env.direct_row(&g, 3), Some(Vec::new()));
    assert!(env.row(&g, 3).is_empty());
    assert!(env.direct_row(&g, 4).is_none());
    assert!(env.direct_row(&g, 5).is_none());
}

#[test]
fn new_aliases_use_live_buckets_and_new_buckets_invalidate_reached_roots() {
    let mut g = Graph::default();
    for _ in 0..5 {
        g.row();
    }
    // Preserve a forwarded path on the original IDs through condensation.
    g.forward(3, 2);
    g.rows.erase(2);
    g.include(0, 1);
    g.include(1, 2);
    g.row_roots = vec![0, 1, 2, 1, 4];
    let mut env = Boundary::default();
    env.add_tail(&g, 1);
    for _ in 0..2 {
        assert_eq!(
            env.row(&g, 2),
            [Atom::Return(1, Transport::Call, vec![], None)]
        );
    }
    env.add_tail(&g, 4);
    env.add_tail(&g, 3);
    env.add_tail(&g, 3);
    assert_eq!(
        env.row(&g, 2),
        [
            Atom::Return(1, Transport::Call, vec![], None),
            Atom::Return(3, Transport::Forward, vec![], None),
        ]
    );
    assert_eq!(
        env.tail_reads.borrow().shared.as_ref().unwrap().cones.edges,
        2
    );
    env.add_tail(&g, 0);
    assert!(env.tail_reads.borrow().shared.is_none());
    assert_eq!(env.row(&g, 2).len(), 3);
}

#[test]
fn compare_every_small_cycle_with_forwarding_and_subtraction() {
    for mask in 0..512 {
        let mut g = Graph::default();
        for _ in 0..3 {
            g.row();
        }
        for i in 0..3 {
            for j in 0..3 {
                if mask & (1 << (3 * i + j)) != 0 {
                    if i < j {
                        g.rows.forward(i, j);
                    } else {
                        g.rows.include(i, j);
                    }
                }
            }
        }
        g.grants.insert(
            0,
            Grant {
                permission: Permission::Glob,
                ..Grant::default()
            },
        );
        g.handled.edit().insert(1, vec![(1, 2)]);
        g.propagate();
        for tails in 0..8 {
            let mut env = Boundary::default();
            for i in 0..3 {
                if tails & (1 << i) != 0 {
                    env.add_tail(&g, i);
                }
            }
            for row in [0, 1, 2, 2, 1, 0] {
                assert_eq!(
                    env.direct_row(&g, row),
                    Some(env.planned_row(&g, row)),
                    "{mask}, {tails}, {row}"
                );
            }
        }
    }
}

#[test]
fn one_wide_result_of_overlapping_prefixes_keeps_linear_storage() {
    const N: usize = 4096;
    let mut g = Graph::default();
    let mut env = Boundary::default();
    for i in 0..N {
        g.row();
        env.add_tail(&g, i);
        if i > 0 {
            g.include(i - 1, i);
        }
    }
    let out = g.row();
    for i in 0..N {
        g.include(i, out);
    }
    assert_eq!(env.row(&g, out).len(), N);
    assert!(env.tail_reads.borrow().shared.is_none());
    assert_eq!(env.row(&g, out).len(), N);
    let reads = env.tail_reads.borrow();
    let pool = reads.shared.as_ref().unwrap();
    assert_eq!(pool.cones.edges, 2 * N - 1);
    assert!(pool.pairs.len() <= pool.cones.edges);
}
