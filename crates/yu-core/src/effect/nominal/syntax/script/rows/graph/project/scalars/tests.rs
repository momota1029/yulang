use super::*;

fn three(mask: usize) -> Graph {
    let mut g = Graph::default();
    for _ in 0..3 {
        g.port();
    }
    for i in 0..3 {
        for j in 0..3 {
            if mask & (1 << (3 * i + j)) != 0 {
                g.before.push(i, j);
            }
        }
    }
    g
}

#[test]
fn minimum_rank_names_the_same_carriers_as_ordered_insertion() {
    for mask in 0..512 {
        let mut g = three(mask);
        // Distinct uses can map to the same collapsed root.
        g.port();
        g.value_roots = vec![0, 1, 2, 0];
        for order in [[3, 1, 0, 2], [2, 0, 1, 3], [1, 2, 3, 0]] {
            g.operators = order.map(|i| (i, i, Arithmetic::Add)).to_vec();
            g.operators.insert(0, (1, 2, Arithmetic::Div));
            for marked in 0..8 {
                let mut env = Boundary::default();
                for i in 0..3 {
                    if marked & (1 << i) != 0 {
                        env.values.insert(i, vec![10 + i]);
                    }
                }
                let mut expected = env.values.clone();
                for i in order {
                    let root = g.value_root(i);
                    let mut found = false;
                    visit(
                        root,
                        |i| &g.before[i],
                        |i| found |= expected.contains_key(&i),
                    );
                    if !found {
                        expected.insert(root, vec![i]);
                    }
                }
                env.name_carriers(&g);
                assert_eq!(
                    env.values, expected,
                    "mask {mask}, order {order:?}, seeds {marked}"
                );
            }
        }
    }
}

#[test]
fn captured_ports_contribute_their_own_bucket_and_bound_before_the_cut() {
    for mask in 0..512 {
        let mut g = three(mask);
        g.ports[0].lower = Bound::scalar(Base::Int);
        g.ports[1].lower = Bound::scalar(Base::Float);
        g.ports[2].lower = Bound::RANGE;
        let mut env = Boundary::default();
        env.values.insert(0, vec![9, 7, 9]);
        env.values.insert(1, vec![5, 7]);
        env.values.insert(2, vec![2]);
        for stops in 0..8 {
            env.captures = Some(Box::new((0..3).filter(|i| stops & (1 << i) != 0).collect()));
            let mut batch = Batch::default();
            for i in [2, 0, 1] {
                assert_eq!(batch.project(&env, &g, i), env.scalar(&g, i));
            }
        }
    }
}

#[test]
fn repeated_arithmetic_inputs_stay_in_one_word_across_a_long_chain() {
    let mut g = Graph::default();
    for _ in 0..128 {
        g.port();
    }
    let x = g.port();
    let y = g.port();
    let mut env = Boundary::default();
    env.values.insert(x, vec![x]);
    env.values.insert(y, vec![y]);
    let mut head = x;
    let mut batch = Batch::default();
    let mut queries = Vec::new();
    for _ in 0..8192 {
        let next = g.port();
        g.before.extend(next, [head, y]);
        head = next;
        queries.push(head);
    }
    for root in queries.into_iter().rev() {
        let (inputs, lower) = batch.project(&env, &g, root);
        assert_eq!(inputs, [x, y]);
        assert_eq!(lower, Bound::NEVER);
    }
    assert!(batch.unions.is_empty());
    assert_eq!(batch.cones.edges, 2 * 8192);
}

#[test]
fn symbolic_overflow_preserves_shared_diamonds_cycles_and_renamed_buckets() {
    let mut g = Graph::default();
    let mut env = Boundary::default();
    for i in 0..160 {
        g.port();
        env.values.insert(i, vec![400 - i, i % 5]);
        if i >= 2 {
            g.before.extend(i, [i - 2, i - 1]);
        }
    }
    g.before.push(140, 150);
    let mut batch = Batch::default();
    for i in 0..160 {
        assert_eq!(batch.project(&env, &g, i), env.scalar(&g, i));
    }
    assert_eq!(batch.slots.len(), 64);
    assert!(!batch.unions.is_empty());
    assert_eq!(batch.cones.edges, 2 * 158 + 1);
    assert!(batch.unions.len() <= batch.cones.edges);
}

#[test]
fn displays_share_the_prefix_across_unrelated_callback_inputs() {
    let mut g = Graph::default();
    let input = g.port();
    let mut head = input;
    for stage in 1..=1024 {
        let next = g.port();
        g.before.push(next, head);
        head = next;
        g.displays.push((head, Formatting::Display));
        if stage % 64 == 0 {
            let other = g.port();
            let row = g.row();
            let callback = g.arrow(other, head, row);
            g.displays.push((callback, Formatting::Debug));
        }
    }
    g.explicit_display.insert(head);
    let mut env = Boundary::default();
    let mut left = TREE_LIMIT;
    env.scan(&g, input, false, &mut left, 0).unwrap();
    let mut series = Series::new(&g);
    let demands = env.displays(&mut series, &mut left).unwrap();
    assert_eq!(demands.len(), 1 + 16);
    assert!(demands[0].explicit);
    assert_eq!(series.batch.unwrap().cones.edges, 1024);
}

#[test]
fn consumed_callback_names_a_predecessor_after_reading_the_receiver_and_key() {
    let mut g = Graph::default();
    let input = g.port();
    let late = g.port();
    let mid = g.port();
    let source = g.port();
    g.before.extend(mid, [input, late]);
    g.before.push(source, mid);
    let row = g.row();
    let callback = g.arrow(late, source, row);
    let item = g.port();
    let key = Selector {
        collection: false,
        explicit: false,
        consumed: Box::new([(callback, false), (source, true)]),
        member: None,
        port: source,
        rows: Vec::new(),
        declaration: None,
    };
    g.elements.push((source, Some(key), item));
    let mut env = Boundary::default();
    let mut left = TREE_LIMIT;
    env.scan(&g, input, false, &mut left, 0).unwrap();
    let demands = env.elements(&g, &mut left, None, None).unwrap();
    assert_eq!(demands[0].inputs, [input]);
    let key = demands[0].key.as_ref().unwrap();
    assert_eq!(key.vars, [input]);
    let Ty::Output(vars, _) = key.consumed[1].0.as_ref() else {
        panic!("expected a scalar argument");
    };
    assert_eq!(vars.as_slice(), [input, late]);
}

#[test]
fn adding_a_collapsed_name_respects_the_capture_cut_on_every_three_port_graph() {
    for mask in 0..512 {
        let mut g = three(mask);
        let alias = g.port();
        g.value_roots = vec![0, 1, 2, 0];
        g.ports[0].lower = Bound::scalar(Base::Int);
        g.ports[1].lower = Bound::RANGE;
        for stops in 0..8 {
            let mut env = Boundary::default();
            let cuts: PortSet = (0..3).filter(|i| stops & (1 << i) != 0).collect();
            let mut reaches = false;
            visit(
                2,
                |i| if cuts.contains(&i) { &[] } else { &g.before[i] },
                |i| reaches |= i == 0,
            );
            env.captures = Some(Box::new(cuts));
            let mut series = Series::new(&g);
            series.read(&env, 2, true);
            series.read(&env, 2, true);
            let cached = series.batch.is_some();
            let mut left = TREE_LIMIT;
            env.scan_with(&mut series, alias, false, &mut left, 0)
                .unwrap();
            assert_eq!(series.batch.is_some(), cached && !reaches);
            for i in [2, 1, 0, 2] {
                let Ty::Output(vars, lower) = series.read(&env, i, true) else {
                    panic!("expected a scalar output");
                };
                assert_eq!((vars, lower), env.scalar(&g, i), "{mask}, {stops}, {i}");
            }
        }
    }
}
