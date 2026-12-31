use super::*;

fn three(mask: usize) -> Graph {
    let mut g = Graph::default();
    for _ in 0..3 {
        g.port();
    }
    for i in 0..3 {
        for j in 0..3 {
            if mask & (1 << (3 * i + j)) != 0 {
                g.ports[i].before.push(j);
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
                        |i| &g.ports[i].before,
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
        g.ports[next].before.extend([head, y]);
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
            g.ports[i].before.extend([i - 2, i - 1]);
        }
    }
    g.ports[140].before.push(150);
    let mut batch = Batch::default();
    for i in 0..160 {
        assert_eq!(batch.project(&env, &g, i), env.scalar(&g, i));
    }
    assert_eq!(batch.slots.len(), 64);
    assert!(!batch.unions.is_empty());
    assert_eq!(batch.cones.edges, 2 * 158 + 1);
    assert!(batch.unions.len() <= batch.cones.edges);
}
