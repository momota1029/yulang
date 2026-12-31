use super::*;

// Compare every predecessor, transfer and permission, including those that
// are not printed in the public row. Vary both the graph and the cut set.
#[test]
fn simultaneous_projection_matches_individual_walks() {
    for edges in 0..256 {
        for consumers in 1..8 {
            let mut g = Graph::default();
            for _ in 0..5 {
                g.row();
            }
            // Origins 0 and 1. The other three rows can share a predecessor,
            // bypass a test, or cycle through a test or the output itself.
            let optional = [
                (0, 2),
                (1, 2),
                (0, 3),
                (1, 3),
                (2, 3),
                (3, 2),
                (4, 2),
                (0, 4),
            ];
            for (bit, (from, to)) in optional.into_iter().enumerate() {
                if edges & (1 << bit) != 0 {
                    g.include(from, to);
                }
            }
            g.include(2, 4);
            g.include(3, 4);
            let mut b = Boundary::default();
            for src in 0..2 {
                b.tails.insert(src, vec![src]);
                g.grants.insert(
                    src,
                    Grant {
                        permission: if src == 0 {
                            Permission::Only(vec![3, 5])
                        } else {
                            Permission::Glob
                        },
                        ..Grant::default()
                    },
                );
            }
            for site in 2..=4 {
                if consumers & (1 << (site - 2)) != 0 {
                    g.calls
                        .insert(site, (site % 2, Permission::Only(vec![3, site as u64])));
                }
            }
            b.correlate(&g);
            check_correlation(&g, &b);
            let mut origins = Vec::new();
            let mut sites = Vec::new();
            visit(
                4,
                |i| &g.rows[i],
                |i| {
                    if i < 2 {
                        origins.push(i);
                    }
                    if b.consumers.contains_key(&i) && b.through.live(i) {
                        sites.push(i);
                    }
                },
            );
            let eligible = origins.len() == 2 && !sites.is_empty();
            let batch = b.batch_plans(&g, 4, &origins, sites);
            assert_eq!(batch.is_some(), eligible);
            if let Some(mut plans) = batch {
                for &src in &origins {
                    assert_eq!(
                        plans.remove(&src),
                        b.plan(&g, src, 4),
                        "edges={edges:08b} consumers={consumers:03b} src={src}"
                    );
                }
                assert!(plans.is_empty());
            }
            let mut expected: Vec<_> = origins
                .into_iter()
                .map(|src| g.returned(src, 4, || b.plan(&g, src, 4), &mut Default::default()))
                .collect();
            expected.sort();
            assert_eq!(b.row(&g, 4), expected);
        }
    }
}

#[test]
fn intermediate_origins_and_subtractions_keep_individual_paths() {
    let mut g = Graph::default();
    for _ in 0..4 {
        g.row();
    }
    g.include(0, 2);
    g.include(1, 2);
    g.include(2, 3);
    g.calls.insert(2, (0, Permission::Hidden));
    let mut b = Boundary::default();
    for src in 0..2 {
        b.tails.insert(src, vec![src]);
    }
    b.correlate(&g);
    assert!(b.batch_plans(&g, 3, &[0, 1], vec![2]).is_some());
    g.handled.edit().insert(3, vec![(2, 3)]);
    assert!(b.batch_plans(&g, 3, &[0, 1], vec![2]).is_none());
    g.handled.edit().clear();
    g.include(0, 1);
    assert!(b.batch_plans(&g, 3, &[0, 1], vec![2]).is_none());
}

// Independent reachability oracle. The first walk ignores all cuts, the
// second walks directly to inputs. Neither uses the relay network.
fn check_correlation(g: &Graph, b: &Boundary) {
    let mut through = HashMap::new();
    let mut inputs = HashMap::<Id, Vec<Id>>::new();
    let mut consumers = HashMap::new();
    let mut sites = Vec::new();
    for (&site, &(receiver, _)) in &g.calls {
        let mut targets = Vec::new();
        let mut strict = false;
        visit(
            receiver,
            |i| g.forwarding(i).unwrap_or_default(),
            |i| {
                if b.tails.contains_key(&i) {
                    targets.push(i);
                } else if g.forwarding(i).is_none() {
                    strict = true;
                }
            },
        );
        if !strict && let [target] = targets.as_slice() {
            consumers.insert(site, *target);
        }
        if !targets.is_empty() {
            sites.push((site, targets));
        }
    }
    assert_eq!(consumers, b.consumers);
    for (site, targets) in sites {
        let origins = |stop: bool| {
            let mut sources = Vec::new();
            visit(
                site,
                |i| {
                    if stop && i != site && consumers.contains_key(&i) {
                        &[]
                    } else {
                        &g.rows[i]
                    }
                },
                |i| {
                    if b.tails.contains_key(&i) {
                        sources.push(i);
                    }
                },
            );
            sources.sort_unstable();
            sources
        };
        let all = origins(false);
        if !all.is_empty() {
            through.insert(site, all);
            let direct = origins(consumers.len() > 1);
            for target in targets {
                inputs.entry(target).or_default().extend_from_slice(&direct);
            }
        }
    }
    for v in inputs.values_mut() {
        v.sort_unstable();
        v.dedup();
    }
    let mut actual = HashMap::<Id, Vec<Id>>::new();
    for &src in b.tails.keys() {
        for site in b.through.reached(src) {
            actual.entry(site).or_default().push(src);
        }
    }
    for &site in g.calls.keys() {
        assert_eq!(b.through.live(site), through.contains_key(&site));
    }
    for v in actual.values_mut() {
        v.sort_unstable();
    }
    assert_eq!(actual, through);
    assert_eq!(b.inputs, inputs);
}

#[test]
fn relays_distinguish_aliases_strict_alternatives_and_intermediate_tails() {
    for alternatives in [vec![0], vec![0, 1], vec![0, 7], vec![6], vec![7]] {
        for tails in [vec![0, 1], vec![0, 1, 3], vec![]] {
            let mut g = Graph::default();
            for _ in 0..8 {
                g.row();
            }
            for (from, to) in [(0, 2), (2, 3), (3, 4), (4, 2), (3, 5)] {
                g.include(from, to);
            }
            for &src in &alternatives {
                g.rows.forward(src, 6);
            }
            g.rows.erase(6);
            for (site, receiver) in [(2, 0), (3, 6), (4, 6), (5, 1)] {
                g.calls.insert(site, (receiver, Permission::Glob));
            }
            let mut b = Boundary::default();
            for src in tails {
                b.tails.insert(src, vec![src]);
            }
            b.correlate(&g);
            check_correlation(&g, &b);
        }
    }
}

#[test]
fn consecutive_projections_forget_labels_but_keep_cycles() {
    let mut g = Graph::default();
    for _ in 0..6 {
        g.row();
    }
    for (from, to) in [(0, 1), (1, 2), (2, 3), (3, 4), (4, 2), (2, 5)] {
        g.include(from, to);
    }
    g.calls.insert(2, (0, Permission::Glob));
    g.handled.edit().insert(3, vec![(7, 1)]);
    let mut walk = Walk::default();
    let dynamic = |i| (i == 2).then_some(0);
    let plan = g
        .project_plan(&mut walk, &[0], 4, &Permission::Glob, dynamic, true)
        .unwrap();
    assert_eq!(
        plan.nodes,
        vec![
            (vec![3], Transfer::Copy),
            (vec![1, 0], Transfer::Consume(0, Permission::Glob)),
            (vec![2], Transfer::Remove(vec![(7, 1)])),
        ]
    );
    // Neither the old target nor the removed operation is a cut now.
    // Also exercise an early return and the generation counter wrapping.
    assert!(
        g.project_plan(&mut walk, &[1], 5, &Permission::Hidden, |_| None, true)
            .is_none()
    );
    walk.generation = usize::MAX;
    let plan = g
        .project_plan(&mut walk, &[1], 5, &Permission::Hidden, dynamic, true)
        .unwrap();
    assert_eq!(
        plan.nodes,
        vec![
            (vec![2], Transfer::Copy),
            (vec![2, 0], Transfer::Consume(0, Permission::Hidden)),
        ]
    );
    let plan = g
        .project_plan(&mut walk, &[2, 1], 2, &Permission::Hidden, dynamic, true)
        .unwrap();
    assert_eq!(plan.nodes, vec![(vec![0, 0], Transfer::Copy)]);
}

// Three origins traverse two callbacks each. The first two share the
// outer test. The third passes the same receiver under a different mask.
// Site numbers deliberately disagree with the direction of evaluation.
#[test]
fn shared_suffix_preserves_each_filter_and_freshens_on_every_open() {
    let mut g = Graph::default();
    for _ in 0..15 {
        g.row();
    }
    let mut b = Boundary::default();
    for src in [0, 1, 2, 11, 12, 13, 14] {
        b.tails.insert(src, vec![src]);
        g.grants.insert(
            src,
            Grant {
                permission: Permission::Glob,
                ..Grant::default()
            },
        );
    }
    for (src, inner, outer, mask) in [
        (0, 9, 5, Permission::Only(vec![3])),
        (1, 8, 4, Permission::Only(vec![3])),
        (2, 6, 7, Permission::Only(vec![7])),
    ] {
        g.include(src, inner);
        g.include(inner, outer);
        g.include(outer, 10);
        g.calls.insert(inner, (11 + src, Permission::Glob));
        g.calls.insert(outer, (14, mask));
    }
    b.correlate(&g);
    let atoms = b.row(&g, 10);
    assert_eq!(atoms.len(), 3);
    for a in &atoms {
        let Atom::Return(src, _, _, Some(plan)) = a else {
            panic!()
        };
        assert!(matches!(**plan, Plan::Chain(_)));
        let individual = b.plan(&g, *src, 10).unwrap();
        for subset in 0..16 {
            for key in [3, 7] {
                let pass = |edge: &Transfer| match edge {
                    Transfer::Consume(i, mask) => {
                        !mask.allows(key) || subset & (1 << (i - 11)) != 0
                    }
                    Transfer::Copy => true,
                    Transfer::Remove(_) => unreachable!(),
                };
                assert_eq!(plan.reaches(pass), individual.reaches(pass));
            }
        }
        for id in [*src, 11, 14] {
            assert_eq!(plan.conditional(id), individual.conditional(id));
            assert_eq!(plan.needs_release(id), individual.needs_release(id));
        }
    }

    let mut opened = Graph::default();
    let mut previous = None;
    for copy in 1..=2 {
        let mut instance = Instance::default();
        let out = opened.row();
        instance.open_row(&mut opened, &atoms, (out, out), &[], &[]);
        assert_eq!(opened.calls.len(), 5 * copy);
        for src in 0..3 {
            let from = instance.tails[&src];
            assert!(opened.depends_on(out, from));
            if let Some(old) = previous {
                assert!(!opened.depends_on(old, from));
            }
            let mut path = Vec::new();
            visit(
                out,
                |i| &opened.rows[i],
                |i| {
                    if let Some(test) = opened.calls.get(&i)
                        && opened.depends_on(i, from)
                    {
                        path.push(test.clone());
                    }
                },
            );
            assert_eq!(
                path,
                vec![
                    (
                        instance.tails[&14],
                        Permission::Only(vec![if src == 2 { 7 } else { 3 }])
                    ),
                    (instance.tails[&(11 + src)], Permission::Glob),
                ]
            );
        }
        previous = Some(out);
    }
}

#[test]
fn a_chain_must_use_every_test_once_with_a_single_predecessor() {
    let mut index = vec![0; 6];
    let mut path = Vec::new();
    assert!(Pending(vec![(5, 4), (2, 0), (4, 2)]).chain(5, 0, &mut index, &mut path));
    assert_eq!(path, [4, 2]);
    for edges in [
        vec![(5, 4), (2, 4), (4, 2)],         // cycle
        vec![(5, 4), (2, 0), (4, 0)],         // disconnected
        vec![(5, 4), (2, 0), (4, 0), (4, 2)], // two inputs
        vec![(5, 4), (2, 0), (3, 2)],         // stale slot for 4
    ] {
        assert!(!Pending(edges).chain(5, 0, &mut index, &mut path));
    }
}

// A long common tail must be walked once per distinct input permission.
// Compare with independent projection and also bound work, since equal
// results alone do not guard against expanding the Cartesian product.
#[test]
fn many_origins_reuse_the_same_suffix_only_with_the_same_permission() {
    let n = 64;
    let to = 3 * n;
    let mut g = Graph::default();
    let mut b = Boundary::default();
    for _ in 0..=to {
        g.row();
    }
    let origins: Vec<Id> = (0..n).collect();
    let sites: Vec<Id> = (n..to).collect();
    for &src in &origins {
        b.tails.insert(src, vec![src]);
        g.grants.insert(
            src,
            Grant {
                permission: if src % 2 == 0 {
                    Permission::Glob
                } else {
                    Permission::Hidden
                },
                ..Grant::default()
            },
        );
        g.include(src, n + src);
        g.include(n + src, 2 * n);
    }
    for &site in &sites {
        g.calls.insert(site, (site % n, Permission::Only(vec![7])));
        if site >= 2 * n {
            g.include(site, site + 1);
        }
    }
    b.correlate(&g);
    check_correlation(&g, &b);
    let batch = b.batch_plans(&g, to, &origins, sites).unwrap();
    // Two full traversals, then two edges per remaining origin.
    assert_eq!(b.walk.borrow().traced, 2 * (n + 2) + 2 * (n - 2));
    for &src in &origins {
        let individual = b.plan(&g, src, to).unwrap();
        for denied in [0, 1, n - 1, n] {
            let pass = |t: &Transfer| {
                !matches!(t, Transfer::Consume(i, mask)
                if *i == denied && mask.allows(7))
            };
            assert_eq!(batch[&src].reaches(pass), individual.reaches(pass));
        }
    }
}

// A prior concrete source is an ordinary intermediate vertex on
// the next route. A stale zero label would silently cut off test 1.
#[test]
fn shared_region_forgets_sources_and_rechecks_visibility() {
    let mut g = Graph::default();
    for _ in 0..5 {
        g.row();
    }
    for i in 0..4 {
        g.include(i, i + 1);
    }
    g.calls.insert(1, (0, Permission::Glob));
    g.calls.insert(3, (0, Permission::Hidden));
    let mut walk = Walk::default();
    walk.region(&g, 4);
    let region = (4, &[1, 3][..]);
    let first = g
        .project_region(
            &mut walk,
            &[2],
            region,
            &Permission::Glob,
            |i| (i == 3).then_some(0),
            true,
        )
        .unwrap();
    assert_eq!(
        first.nodes,
        vec![
            (vec![2], Transfer::Copy),
            (vec![0], Transfer::Consume(0, Permission::Hidden))
        ]
    );
    let second = g
        .project_region(
            &mut walk,
            &[0],
            region,
            &Permission::Glob,
            |i| (i == 1).then_some(0),
            true,
        )
        .unwrap();
    assert_eq!(
        second.nodes,
        vec![
            (vec![2], Transfer::Copy),
            (vec![0], Transfer::Consume(0, Permission::Glob))
        ]
    );
}

#[test]
fn fixed_operation_marks_match_individual_source_walks() {
    let mut walk = Walk {
        generation: usize::MAX - 1,
        ..Walk::default()
    };
    for edges in 0..64 {
        let mut g = Graph::default();
        for _ in 0..5 {
            g.row();
        }
        for (bit, (from, to)) in [(0, 2), (1, 3), (2, 3), (3, 2), (2, 4), (3, 4)]
            .into_iter()
            .enumerate()
        {
            if edges & (1 << bit) != 0 {
                g.include(from, to);
            }
        }
        g.handled.edit().insert(3, vec![(1, 0)]);
        let op = Operation {
            parent: 1,
            op: 0,
            name: "get".into(),
        };
        for from in [0, 1, 0] {
            g.emit(op.clone(), from);
        }
        g.propagate();
        for to in 0..5 {
            assert!(g.visible(to).len() <= 1);
            for key in [(1, 0), (2, 0)] {
                for skip in 0..=5 {
                    let mut seen = HashSet::new();
                    let expected = [0, 1, 0]
                        .into_iter()
                        .any(|from| g.filtered(from, key, &mut seen, |i| i == skip, |i| i == to));
                    assert_eq!(
                        walk.bypass(&g, key, &[0, 1, 0], to, |i| i == skip),
                        expected
                    );
                    assert!(walk.work.is_empty());
                    if skip == 5 && key == (1, 0) {
                        assert_eq!(!g.visible(to).is_empty(), expected);
                    }
                }
            }
        }
    }
}

#[test]
fn scalar_walk_does_not_allocate_per_binding_for_disjoint_ports() {
    let mut g = Graph::default();
    for _ in 0..256 {
        g.port();
    }
    g.before.push(1, 0);
    let mut walk = Walk::default();
    let mut seen = vec![];
    walk.values(&g, 1, |i| seen.push(i));
    assert_eq!(seen, [1, 0]);
    assert!(walk.seen.is_empty());

    let r = g.row();
    walk.region(&g, r);
    g.members.extend([0, 1]);
    walk.values(&g, 1, |i| seen.push(i));
    assert_eq!(walk.seen.len(), 1);
    g.members.clear();
    walk.values(&g, 1, |i| seen.push(i));
    assert_eq!(seen, [1, 0, 1, 0, 1, 0]);
    assert_eq!(walk.region(&g, r), [r]);
}
