use super::*;

#[test]
fn check_upper_masks() {
    for a in (u8::MIN..=u8::MAX).map(Union) {
        for b in (u8::MIN..=u8::MAX).map(Union) {
            assert_eq!(
                a.meet(b),
                a.downward().intersect(b.downward()).canonical(),
                "{a:?} {b:?}"
            );
        }
    }
}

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
                            fixed: None,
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
                fixed: None,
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

fn named_inputs(g: &mut System, n: usize, width: usize) -> Vec<Function> {
    (0..n)
        .map(|_| {
            let input = g.fresh(Union::NEVER);
            for _ in 0..width {
                g.fresh(Union::NEVER);
            }
            Function {
                fixed: None,
                range: input..g.len(),
                result: Place {
                    first: input + 1,
                    shape: Shape::Named { owner: 0, width },
                },
                calls: Vec::new(),
            }
        })
        .collect()
}

// Three port variables follow the ordinary ranges, just as in a role
// demand. Make all inputs reach a common subgraph, but only some ports.
// The fourth column is unreachable, so no individual walk exits early.
#[test]
fn all_directed_three_center_graphs_preserve_every_output_bit() {
    for mask in 0..512 {
        let mut g = System::default();
        let fs = named_inputs(&mut g, 12, 4);
        let start = g.len();
        for _ in 0..3 {
            g.fresh(Union::NEVER);
        }
        for (i, f) in fs.iter().enumerate() {
            g.edge(f.range.start, start + i % 3);
            for j in 0..3 {
                g.edge(start + j, f.result.first + j);
            }
        }
        let mut path = [[false; 3]; 3];
        for (i, row) in path.iter_mut().enumerate() {
            row[i] = true;
            for (j, cell) in row.iter_mut().enumerate() {
                if mask & (1 << (i * 3 + j)) != 0 {
                    g.edge(start + i, start + j);
                    *cell = true;
                }
            }
        }
        for k in 0..3 {
            for i in 0..3 {
                for j in 0..3 {
                    path[i][j] |= path[i][k] && path[k][j];
                }
            }
        }
        let members: Vec<_> = (0..fs.len()).rev().collect();
        let mut saved: Vec<_> = members.iter().map(|_| None).collect();
        g.project(&members, &fs, start..g.len(), &mut Vec::new(), &mut saved)
            .unwrap();
        for (i, p) in saved.into_iter().enumerate() {
            let flags = p
                .unwrap()
                .columns()
                .iter()
                .map(|x| x.forwards)
                .collect::<Vec<_>>();
            let [x, y, z] = path[i % 3];
            assert_eq!(flags, [x, y, z, false], "mask {mask}, function {i}");
        }
    }
}

#[test]
fn repeated_words_and_partial_tail_do_not_reuse_another_inputs_bits() {
    let mut g = System::default();
    // Leave unrelated cells before and after this non-contiguous group.
    let fs = named_inputs(&mut g, 281, 3);
    let members: Vec<_> = (1..280).step_by(2).rev().collect();
    let start = g.len();
    let common = g.fresh(Union::NEVER);
    let side = g.fresh(Union::NEVER);
    let mut edges = 0;
    for (k, &i) in members.iter().enumerate() {
        let f = &fs[i];
        g.edge(f.range.start, common);
        g.edge(common, f.result.first);
        g.edge(side, f.result.first + 1);
        edges += 3;
        if k % 3 == 1 {
            g.edge(f.range.start, side);
            edges += 1;
        }
    }
    let mut saved: Vec<_> = fs.iter().map(|_| None).collect();
    let visits = g
        .project(&members, &fs, start..g.len(), &mut Vec::new(), &mut saved)
        .unwrap();
    assert!(visits <= (2 + members.len().div_ceil(64)) as u128 * edges);
    for (k, &i) in members.iter().enumerate() {
        let flags = saved[i]
            .as_ref()
            .unwrap()
            .columns()
            .iter()
            .map(|x| x.forwards)
            .collect::<Vec<_>>();
        assert_eq!(flags, [true, k % 3 == 1, false], "input {k}");
        assert!(saved[i - 1].is_none());
    }
}

#[test]
fn shared_cycle_pays_for_only_two_individual_walks() {
    let mut g = System::default();
    let n = 1024;
    let fs = named_inputs(&mut g, n, 1);
    for i in 0..n {
        g.edge(fs[i].range.start, fs[(i + 1) % n].range.start);
    }
    let members: Vec<_> = (0..n).collect();
    let mut saved: Vec<_> = fs.iter().map(|_| None).collect();
    let visits = g
        .project(&members, &fs, g.len()..g.len(), &mut Vec::new(), &mut saved)
        .unwrap();
    assert_eq!(visits, 2 * n as u128);
    assert!(
        saved
            .iter()
            .all(|p| !p.as_ref().unwrap().columns()[0].forwards)
    );
}

#[test]
fn a_shared_cycle_with_distinct_exits_needs_only_one_transfer_pass() {
    let mut g = System::default();
    let n = 1024;
    let fs = named_inputs(&mut g, n, 2);
    for (i, f) in fs.iter().enumerate() {
        g.edge(f.range.start, fs[(i + 1) % n].range.start);
        g.edge(f.range.start, f.result.first + i % 2);
    }
    let members: Vec<_> = (0..n).rev().collect();
    let mut saved: Vec<_> = fs.iter().map(|_| None).collect();
    let visits = g
        .project(&members, &fs, g.len()..g.len(), &mut Vec::new(), &mut saved)
        .unwrap();
    // Two full walks (2n edges each), then just the n crossing edges.
    assert_eq!(visits, 5 * n as u128);
    for (i, p) in saved.iter().enumerate() {
        let cols = p.as_ref().unwrap().columns();
        assert!(cols[i % 2].forwards);
        assert!(!cols[1 - i % 2].forwards);
    }
}

#[test]
fn interleaved_components_read_their_own_columns_across_the_word_boundary() {
    for k in [63usize, 64, 65] {
        let mut g = System::default();
        let n = 3 * k;
        let fs = named_inputs(&mut g, n, 2);
        for (i, f) in fs.iter().enumerate() {
            let neighbor = (i + 1) % n;
            g.edge(f.range.start, fs[(i + k) % n].range.start);
            g.edge(f.range.start, f.result.first + i % 2);
            // Only a different input component reaches the other column.
            g.edge(f.range.start, fs[neighbor].result.first + 1 - neighbor % 2);
        }
        let members: Vec<_> = (0..n).collect();
        let mut saved: Vec<_> = fs.iter().map(|_| None).collect();
        let visits = g
            .project(&members, &fs, g.len()..g.len(), &mut Vec::new(), &mut saved)
            .unwrap();
        // k+1 walks of 9 edges leave 2k-1 inputs in all k components.
        assert_eq!(visits, (9 * (k + 1) + 6 * k * k.div_ceil(64)) as u128);
        for (i, p) in saved.iter().enumerate() {
            let cols = p.as_ref().unwrap().columns();
            assert!(cols[i % 2].forwards);
            assert!(!cols[1 - i % 2].forwards);
        }
    }
}

#[test]
fn edgeless_profiles_still_check_unused_cells_and_each_raw_column() {
    let mut g = System::default();
    let mut fs = named_inputs(&mut g, 1, 2);
    let f = &mut fs[0];
    let raw = Union::atom(Base::Int).join(Union::atom(Base::Rat));
    g.seed(f.result.first, raw);
    g.require(f.range.start, Union::atom(Base::Bool));
    let unused = g.fresh(Union::atom(Base::Str));
    f.range.end = g.len();
    let result = g.isolated(0, f).unwrap().unwrap();
    let cols = result.columns();
    assert_eq!(cols[0].lower, raw);
    assert_eq!(cols[1].lower, Union::NEVER);
    assert!(
        cols.iter()
            .all(|c| c.upper == Union::atom(Base::Bool) && !c.forwards)
    );
    f.result.first = f.range.start;
    let same = g.isolated(0, f).unwrap().unwrap();
    assert!(same.columns()[0].forwards && !same.columns()[1].forwards);
    g.require(unused, Union::atom(Base::Int));
    assert!(matches!(
        g.isolated(0, f),
        Err(Diagnostic {
            function: 0,
            error: Error::Inconsistent
        })
    ));
    g.edge(f.range.start, unused);
    assert!(g.isolated(0, f).unwrap().is_none());
}

#[test]
fn ordered_calls_keep_reverse_diagnostics_and_role_validation() {
    use super::super::demands::{Plan, Scope, Slot};
    use crate::method::demand::{Bounds, Demand};
    for bad_role in [false, true] {
        let mut g = System::default();
        let fs = named_inputs(&mut g, 3, 1);
        for f in &fs {
            g.seed(f.result.first, Union::atom(Base::Bool));
            g.require(f.result.first, Union::atom(Base::Int));
        }
        let roles = if bad_role {
            // A role error must precede the interval error in the same
            // function, even if no call requires a partition.
            let scope = Scope {
                sites: vec![
                    vec![],
                    vec![],
                    vec![Demand {
                        role: 0,
                        inputs: vec![Bounds::at(Slot::Variable(1)), Bounds::at(Slot::Local(7, 0))],
                        outputs: vec![],
                    }],
                ],
                ..Scope::default()
            };
            Plan::prepare(3, scope).unwrap()
        } else {
            None
        };
        let why = g
            .solve(&fs, roles, &[], &mut [], &Default::default())
            .unwrap_err();
        assert_eq!(why.function, 2);
        assert_eq!(
            why.error,
            if bad_role {
                Error::Unbound(7)
            } else {
                Error::Inconsistent
            }
        );
    }
}

#[test]
fn ordered_self_call_and_forward_import_keep_precision_patch() {
    use super::super::{Arithmetic, Instruction, Op};
    let mut g = System::default();
    // The caller imports the callee's patched result. The callee also
    // calls itself, so that edge must stay local to its singleton.
    let mut fs = Vec::new();
    let mut pending = Vec::new();
    for owner in 0..2 {
        let input = g.fresh(Union::NEVER);
        let returned = g.fresh(Union::NEVER);
        let mut ops = Vec::new();
        let output = if owner == 1 {
            let other = g.fresh(Union::atom(Base::Int));
            let sum = g.fresh(Union::NEVER);
            ops.push(Precision::new(Op::Add, Base::Float, input, other, sum, 0).unwrap());
            sum
        } else {
            returned
        };
        pending.push(ops);
        fs.push(Function {
            fixed: None,
            range: input..g.len(),
            result: Place::scalar(output),
            calls: vec![Call {
                target: 1,
                arg: input,
                out: returned,
            }],
        });
    }
    let mut code = [(vec![], 0), (vec![Instruction::Op(Op::Add)], 0)];
    let solved = g
        .solve(&fs, None, &pending, &mut code, &Default::default())
        .unwrap();
    assert!(matches!(
        code[1].0[0],
        Instruction::Op(Op::Real(Arithmetic::Add))
    ));
    let float = Union::atom(Base::Float);
    for entry in solved {
        assert_eq!(
            entry.scalar(),
            Some(Signature {
                upper: float.downward(),
                lower: float,
                forwards: false,
            })
        );
    }
}
