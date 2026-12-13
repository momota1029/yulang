use super::*;

// Enumerate all six directed non-loop edges on three centers. The middle
// center carries both bounds. Compare the inferred interface with every
// satisfying assignment, including cycles that constrain the input.
#[test]
fn projection_matches_declarative_models() {
    let edges = [(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)];
    // Membership is pointwise. Enumerate the original eight masks
    // simultaneously, then repeat with the two new numeric bits.
    for shift in [0, 2] {
        let unions = || (0..8).map(|m| Union(m << shift));
        for mask in 0..64 {
            let active = edges
                .iter()
                .enumerate()
                .filter_map(|(i, e)| (mask & (1 << i) != 0).then_some(*e));
            for lower in unions() {
                for upper in unions() {
                    let mut graph = System::default();
                    graph.fresh(Union::NEVER);
                    graph.fresh(lower);
                    graph.fresh(Union::NEVER);
                    graph.require(1, upper);
                    for (a, b) in active.clone() {
                        graph.edge(a, b);
                    }
                    let inferred = graph.solve(
                        &[Function {
                            range: 0..3,
                            result: Place::scalar(2),
                            calls: vec![],
                        }],
                        None,
                        &[],
                        &mut [],
                        &Default::default(),
                    );
                    // Instance in UnionInterval.lean allows widening the argument
                    // at the parameter and widening the result at the caller.
                    let mut offers = [[false; 32]; 32];
                    for param in unions() {
                        for mid in unions() {
                            if !(lower.subset(mid) && mid.subset(upper)) {
                                continue;
                            }
                            for result in unions() {
                                let values = [param, mid, result];
                                if active.clone().all(|(a, b)| values[a].subset(values[b])) {
                                    for input in unions().filter(|u| u.subset(param)) {
                                        for output in unions().filter(|&u| result.subset(u)) {
                                            offers[input.0 as usize][output.0 as usize] = true;
                                        }
                                    }
                                }
                            }
                        }
                    }
                    assert_eq!(inferred.is_ok(), offers.iter().flatten().any(|&x| x));
                    for input in unions() {
                        let actual = inferred
                            .as_ref()
                            .ok()
                            .and_then(|s| s[0].scalar()?.apply(input));
                        for output in unions() {
                            assert_eq!(
                                actual.is_some_and(|a| a.subset(output)),
                                offers[input.0 as usize][output.0 as usize],
                                "edges {mask}, {lower}..{upper}, {input} -> {output}"
                            );
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn directed_transfers_join_inputs_without_equating_sources() {
    let int = Union::atom(Base::Int);
    let text = Union::atom(Base::Str);
    let solve = |upper| {
        let mut graph = System::default();
        let functions = [int, text, Union::NEVER].map(|seed| {
            let start = graph.len();
            graph.fresh(Union::NEVER);
            graph.fresh(seed);
            Function {
                range: start..start + 2,
                result: Place::scalar(start + 1),
                calls: vec![],
            }
        });
        graph.require(1, int);
        graph.require(5, upper);
        graph.solve(
            &functions,
            None,
            &[],
            &mut [],
            &super::super::Links {
                flow: vec![(0, 2), (1, 2)],
                ..Default::default()
            },
        )
    };
    let profiles = solve(Union::ALL).unwrap();
    let result = |i: usize| profiles[i].scalar().unwrap().apply(Union::NEVER).unwrap();
    assert_eq!(result(0), int);
    assert_eq!(result(1), text);
    assert_eq!(result(2), int.join(text));
    assert!(solve(int).is_err());
}
