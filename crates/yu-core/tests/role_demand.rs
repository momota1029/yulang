use yu_core::method::demand::{Bounds, Demand, Requirements};

#[test]
fn reverse_index_matches_forward_search_for_every_three_role_graph() {
    // A head's bits say which roles have one visible implementation.
    let unique = |role: u64, head: u8| head & (1 << role) != 0;
    for edges in 0..512 {
        let mut graph = Requirements::default();
        for i in 0..9 {
            if edges & (1 << i) != 0 {
                graph.require(i / 3, i % 3);
            }
        }
        let bad = graph.blocked(0..8, unique);
        for role in 0..3 {
            let needs = graph.reachable(role);
            for head in 0..8 {
                assert_eq!(
                    unique(role, head) && !bad.contains(&(role, head)),
                    needs.iter().all(|&r| unique(r, head)),
                    "edges={edges} role={role} head={head}",
                );
            }
        }
    }
}

#[test]
fn long_path_checks_each_prerequisite_once_per_distinct_head() {
    let mut graph = Requirements::default();
    let n = 4096;
    for i in 0..n {
        graph.require(i, i + 1);
        graph.require(i, i + 1);
    }
    let mut checked = 0;
    let bad = graph.blocked([0, 1, 0], |role, head| {
        checked += 1;
        role != n || head == 1
    });
    assert_eq!(checked, 2 * n);
    assert_eq!(bad.len() as u64, n + 1);
    assert!(bad.contains(&(0, 0)));
}

fn var(center: u64, upper: &[u64]) -> Bounds {
    Bounds {
        center,
        upper: upper.to_vec(),
        ..Bounds::default()
    }
}

fn mul(i: u64, a: &[u64], b: &[u64]) -> Demand {
    Demand {
        role: 0,
        inputs: vec![var(20 + i, a), var(50 + i, b)],
        outputs: vec![(1, var(70 + i, &[]))],
    }
}

#[test]
fn new_matches_cross_multiple_components_without_losing_named_outputs() {
    let mut ds = [
        mul(0, &[1, 2], &[3]),
        mul(1, &[2, 4], &[3, 5]),
        mul(2, &[1], &[5]),
        mul(3, &[2], &[7]),
    ];
    ds[1].outputs.clear();
    ds[2].outputs.push((9, var(91, &[])));
    ds[3].outputs = ds[0].outputs.clone();
    for order in [[0, 1, 2, 3], [2, 3, 1, 0], [1, 0, 3, 2]] {
        let groups = Requirements::default().group(&order.map(|i| ds[i].clone()));
        assert_eq!(groups.len(), 2);
        let joined = &groups[0];
        assert_eq!(
            joined.origins,
            (0..4).filter(|&i| order[i] != 3).collect::<Vec<_>>()
        );
        assert!(joined.constraints.contains(&(70, 72)));
        assert!(joined.constraints.contains(&(72, 70)));
        assert_eq!(joined.outputs[&9], 91);
    }
}

#[test]
fn inclusion_is_directed_transitive_and_keeps_output_names_local() {
    let mut graph = Requirements::default();
    graph.require(1, 2);
    graph.require(2, 0);
    graph.require(2, 1);
    let mut ring = mul(0, &[1], &[2]);
    ring.role = 1;
    let groups = graph.group(&[ring, mul(1, &[1], &[2])]);
    assert_eq!(groups.len(), 3);
    let add = groups.iter().find(|x| x.role == 0).unwrap();
    assert_eq!(add.origins, [0, 1]);
    assert_eq!(add.outputs[&1], 71);
    assert_eq!(groups[0].origins, [0]);
    assert_eq!(groups[0].outputs[&1], 70);
}

#[test]
fn endpoint_overlap_is_insufficient_and_output_constraints_propagate() {
    let d = |i| Demand {
        role: 4,
        inputs: vec![Bounds {
            upper_terms: vec![7],
            ..var(i, &[])
        }],
        outputs: vec![(
            0,
            Bounds {
                lower_terms: vec![23 + i],
                upper_terms: vec![27 + i],
                ..var(5 + i, &[])
            },
        )],
    };
    let req = Requirements::default();
    assert_eq!(req.group(&[d(0), d(1)]).len(), 2);
    let mut ds = [d(0), d(1)];
    for x in &mut ds {
        x.inputs.clear();
    }
    let g = req.group(&ds);
    assert_eq!(g.len(), 1);
    for edge in [(5, 6), (6, 5), (23, 5), (24, 5), (5, 27), (5, 28)] {
        assert!(g[0].constraints.contains(&edge));
    }
}

#[test]
fn unary_chain_shares_one_role_and_keeps_all_sites() {
    let plus: Vec<_> = (0..1024)
        .map(|i| Demand {
            role: 1,
            inputs: vec![Bounds {
                lower: vec![i],
                ..var(i + 1, &[])
            }],
            outputs: vec![],
        })
        .collect();
    let groups = Requirements::default().group(&plus);
    assert_eq!(groups.len(), 1);
    assert!(groups[0].origins.iter().copied().eq(0..plus.len()));
    assert!(groups[0].constraints.len() <= 3 * plus.len());
}

#[test]
fn equal_associated_results_propagate_only_from_a_seed() {
    let graph = Requirements::default();
    let n = 1024;
    // Closing the chain into a cycle does not justify any of the pairs.
    let mut ds: Vec<_> = (0..2 * n)
        .map(|i| Demand {
            role: i / 2,
            inputs: vec![var(i, &[])],
            outputs: vec![(0, var((i + 2) % (2 * n), &[]))],
        })
        .collect();
    assert_eq!(graph.group(&ds).len(), ds.len());
    ds[1].inputs[0].center = 0;
    for _ in 0..2 {
        let groups = graph.group(&ds);
        assert_eq!(groups.len(), n as usize);
        for (i, g) in groups.iter().enumerate() {
            assert_eq!(g.origins, [2 * i, 2 * i + 1]);
        }
        ds.reverse();
    }
}

#[test]
fn input_identification_can_complete_another_roles_partial_match() {
    let mut ds = [
        mul(0, &[7], &[8]),
        mul(1, &[7], &[8]),
        mul(2, &[20], &[50]),
        mul(3, &[21], &[51]),
    ];
    for d in &mut ds[2..] {
        d.role = 1;
    }
    let graph = Requirements::default();
    assert_eq!(graph.group(&ds).len(), 2);
    ds[3].inputs[1].upper.clear();
    assert_eq!(graph.group(&ds).len(), 3);
}

#[test]
fn a_repeated_output_within_one_site_links_inputs_but_an_unrelated_name_does_not() {
    let mut ds = [
        mul(0, &[1], &[3]),
        mul(1, &[2], &[3]),
        Demand {
            role: 1,
            inputs: vec![],
            outputs: vec![(7, var(1, &[])), (7, var(2, &[]))],
        },
    ];
    let graph = Requirements::default();
    assert_eq!(graph.group(&ds).len(), 2);
    ds[2].outputs[1].0 = 8;
    assert_eq!(graph.group(&ds).len(), 3);
}
