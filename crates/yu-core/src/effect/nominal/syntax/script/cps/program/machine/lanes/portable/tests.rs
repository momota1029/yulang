use super::*;

#[test]
fn scan_edges_keep_both_old_and_new_values_and_operand_order() {
    use Arithmetic::*;
    use real::{Guarded, Op, Plan};
    let compile = |outputs: [Slot; 2]| {
        let plan = Guarded {
            code: Plan {
                ops: Box::new([
                    Op::Binary(3, Sub, 2, 0),
                    Op::Binary(4, Greater, 0, 2),
                    Op::Unless(4, 6),
                    Op::Binary(5, Sub, 3, 1),
                    Op::Copy(6, 5),
                    Op::Jump(8),
                    Op::Binary(7, Sub, 0, 1),
                    Op::Copy(6, 7),
                ]),
                outputs: Box::new(outputs),
                tuple: true,
            },
            inputs: Box::new([]),
        };
        Kernel::lower_fields(
            &plan,
            &[Word::Unit; real::SLOTS],
            &[Kind::Int; 2],
            Kind::Int,
            None,
        )
        .unwrap()
    };
    let mut vm = Workspace::default();
    for (outputs, staged) in [([3, 6], true), ([6, 3], false)] {
        let code = compile(outputs);
        assert_eq!(scans::plan(&code, &mut Vec::new()).is_some(), staged);
        for n in [127, 128, 129, 257] {
            let data = (0..n).map(|i| i as i64 % 5 - 2).collect::<Vec<_>>();
            let grid = Grid {
                columns: SmallVec::new(),
                rows: Axis::Range(0),
                cols: Axis::Values(Cow::Borrowed(&data)),
                height: 1,
                width: n,
            };
            let init = [3i64, -1, 0, 0];
            let expected = data.iter().try_fold(init, |[a, b, _, _], &x| {
                let next = x.checked_sub(a)?;
                let second = (if a > x { next } else { a }).checked_sub(b)?;
                Some(if staged {
                    [next, second, 0, 0]
                } else {
                    [second, next, 0, 0]
                })
            });
            assert_eq!(
                vm.run(&code, &grid, &[0; real::SLOTS], init, &mut Vec::new()),
                expected
            );
        }
    }
}

#[test]
fn columns_match_individual_steps_including_partial_blocks() {
    use Arithmetic::*;
    let extreme = [
        i64::MAX,
        i64::MIN,
        0,
        1,
        -1,
        1 << 53,
        f64::NAN.to_bits() as i64,
        f64::INFINITY.to_bits() as i64,
        f64::NEG_INFINITY.to_bits() as i64,
        1.25f64.to_bits() as i64,
    ];
    for kind in [Kind::Int, Kind::Real] {
        for op in [Add, Sub, Mul, Div, Eq, Less, Greater] {
            for len in [1, 3, 31, 65, WIDTH - 1, WIDTH] {
                for edge in [false, true] {
                    let a = std::array::from_fn(|i| {
                        if edge {
                            extreme[i % extreme.len()]
                        } else {
                            i as i64 - 7
                        }
                    });
                    let b = std::array::from_fn(|i| {
                        if edge {
                            extreme[(i / 10) % extreme.len()]
                        } else {
                            i as i64 + 1
                        }
                    });
                    let want = (0..len)
                        .map(|i| apply(kind, op, a[i], b[i]))
                        .collect::<Option<Vec<_>>>();
                    let mut out = [-78; WIDTH];
                    let result = binary(&a, &b, &mut out[..len], kind, op, true);
                    assert_eq!(result.map(|_| &out[..len]), want.as_deref());
                    assert!(out[len..].iter().all(|&x| x == -78));
                }
            }
        }
    }
}

#[test]
fn ordered_comparisons_select_original_bits_in_both_operand_orders() {
    use Arithmetic::*;
    let bits = |x: f64| x.to_bits() as i64;
    let vs = [
        -0.0,
        0.0,
        f64::NAN,
        f64::from_bits(0xfff8_1234_5678_9abc),
        -1.25,
        1.25,
        f64::INFINITY,
    ];
    for op in [Less, Greater, Eq] {
        for keep in [false, true] {
            for reverse in [false, true] {
                for &a in &vs {
                    for &v in &vs {
                        let (x, y) = if reverse { (v, a) } else { (a, v) };
                        let test = match op {
                            Less => x < y,
                            Greater => x > y,
                            Eq => x == y,
                            _ => unreachable!(),
                        };
                        let want = if test == keep { a } else { v };
                        let got = select(Kind::Real, op, reverse, keep, bits(a), &[bits(v)]);
                        assert_eq!(got, Some(bits(want)));
                    }
                }
            }
        }
    }
}

#[test]
fn ordered_real_edges_keep_every_exposed_bit() {
    use Arithmetic::*;
    let values = [
        -0.,
        0.,
        f64::from_bits(1),
        -1.,
        1.,
        4.,
        f64::MAX,
        -f64::MAX,
        f64::INFINITY,
        f64::NEG_INFINITY,
        f64::from_bits(0xfff8_1234_5678_9abc),
        f64::from_bits(0x7ff0_0000_0000_0042),
    ]
    .map(|x| x.to_bits() as i64);
    for op in [Add, Sub, Mul, Div] {
        for reverse in [true, false] {
            for seed in values {
                assert_eq!(ordered::Real::Total(&[]).run(op, reverse, seed), Some(seed));
                for start in 0..values.len() {
                    let xs = &values[start..];
                    let mut old = [0; 12];
                    let mut data = xs.to_vec();
                    let out = ordered::Real::History {
                        old: &mut old,
                        data: &mut data,
                    }
                    .run(op, reverse, seed);
                    let mut a = seed;
                    for (i, &x) in xs.iter().enumerate() {
                        assert_eq!(old[i], a);
                        a = if reverse {
                            real_word(op, x, a)
                        } else {
                            real_word(op, a, x)
                        };
                        assert_eq!(data[i], a);
                    }
                    assert_eq!(out, Some(a));
                    assert_eq!(ordered::Real::Total(xs).run(op, reverse, seed), Some(a));
                }
            }
        }
    }
}

#[test]
fn only_arithmetic_visible_through_nested_selections_changes_nan_bits() {
    use Arithmetic::*;
    use real::{Guarded, Op, Plan};
    // x>0 ? ((x-x)+x == x ? x : x-x) : x
    // The input NaN gets forwarded, Inf-Inf must be canonical, and a
    // second intermediate result is observable only by a comparison.
    let plan = Guarded {
        code: Plan {
            ops: Box::new([
                Op::Literal(1, 0),
                Op::Binary(2, Greater, 0, 1),
                Op::Unless(2, 12),
                Op::Binary(3, Sub, 0, 0),
                Op::Binary(4, Add, 3, 0),
                Op::Binary(5, Eq, 4, 0),
                Op::Unless(5, 9),
                Op::Copy(6, 0),
                Op::Jump(10),
                Op::Copy(6, 3),
                Op::Copy(7, 6),
                Op::Jump(13),
                Op::Copy(7, 0),
            ]),
            outputs: Box::new([7]),
            tuple: false,
        },
        inputs: Box::new([]),
    };
    let code = Kernel::lower(&plan, &[Word::Unit; real::SLOTS], None, Kind::Real, None).unwrap();
    let exposed = |op| {
        code.nodes
            .iter()
            .find(|n| matches!(n.op, Expr::Binary(o,..) if o == op))
            .unwrap()
            .exposed
    };
    assert!(exposed(Sub));
    assert!(!exposed(Add));
    let data = [
        0xfff8_0000_0000_0042_u64,
        0x7ff0_0000_0000_4321,
        f64::INFINITY.to_bits(),
        0,
        (-0.0_f64).to_bits(),
        1,
        1.5_f64.to_bits(),
    ]
    .map(|n| n as i64);
    let input = data.repeat(41);
    let mut expected = data;
    expected[2] = f64::NAN.to_bits() as i64;
    let mut out = Vec::new();
    let grid = Grid {
        columns: SmallVec::new(),
        rows: Axis::Range(0),
        cols: Axis::Values(Cow::Borrowed(&input)),
        height: 1,
        width: input.len(),
    };
    Workspace::default()
        .run(&code, &grid, &[0; real::SLOTS], scalar(0), &mut out)
        .unwrap();
    assert_eq!(out, expected.repeat(41));
}

#[test]
fn conversions_reject_inexact_words_anywhere_in_a_partial_column() {
    use real::{Guarded, Op, Plan};
    let plan = Guarded {
        code: Plan {
            ops: Box::new([Op::Cast(1, 0, Base::Float)]),
            outputs: Box::new([1]),
            tuple: false,
        },
        inputs: Box::new([]),
    };
    let code = Kernel::lower(&plan, &[Word::Unit; real::SLOTS], None, Kind::Int, None).unwrap();
    let mut data = [0; WIDTH * 2 + 3];
    let run = |data: &[i64]| {
        let mut out = Vec::new();
        let grid = Grid {
            columns: SmallVec::new(),
            rows: Axis::Range(0),
            cols: Axis::Values(Cow::Borrowed(data)),
            height: 1,
            width: data.len(),
        };
        Workspace::default().run(&code, &grid, &[0; real::SLOTS], scalar(0), &mut out)?;
        Some(out)
    };
    for i in [0, WIDTH - 1, WIDTH, WIDTH * 2 + 2] {
        for n in [
            i64::MIN,
            -(1 << 53) - 1,
            -(1 << 53),
            1 << 53,
            (1 << 53) + 1,
            i64::MAX,
        ] {
            data[i] = n;
            assert_eq!(
                run(&data),
                data.iter()
                    .copied()
                    .map(convert)
                    .collect::<Option<Vec<_>>>()
            );
        }
        data[i] = 0;
    }
}

#[test]
fn a_choice_of_words_uses_real_comparisons_even_for_unordered_inputs() {
    use Arithmetic::{Eq, Greater, Less};
    use Expr::*;
    let real = Kind::Real;
    let bit = Kind::Bit;
    let words = [
        0.0f64,
        -0.0,
        1.5,
        -2.0,
        f64::INFINITY,
        f64::from_bits(0xfff8_0000_0000_0071),
    ];
    let bits = |x: f64| x.to_bits() as i64;
    // Tests on the old value can use a different column than the
    // replacement. Both comparisons and the gate affect the outcome.
    for op in [Eq, Less, Greater] {
        let nodes = [
            (real, Seed(0), true),
            (real, Item, false),
            (bit, Column(0), false),
            (real, Column(1), false),
            (bit, Binary(op, 3, 0), true),
            (bit, Binary(Less, 0, 1), true),
            (real, Choose(4, 1, 0), true),
            (real, Choose(5, 0, 1), true),
            (real, Choose(2, 6, 7), true),
        ];
        let mut code = Kernel {
            nodes: nodes
                .into_iter()
                .map(|(kind, op, seed)| Node {
                    kind,
                    op,
                    uses: Uses {
                        seed,
                        item: !matches!(op, Seed(_)),
                        row: false,
                    },
                    exposed: true,
                })
                .collect(),
            outputs: [8].into_iter().collect(),
            fold: true,
            counts: (0, 0),
        };
        let mut state: Vec<_> = (4..=8).map(|i| (i as u8, nodes[i].1)).collect();
        let plan = choice::Choice::prepare(&code, &state).unwrap();
        let mut columns = [[0; WIDTH]; 4];
        for old in words {
            for v in words {
                for x in words {
                    for gate in [false, true] {
                        columns[1][0] = bits(v);
                        columns[2][0] = i64::from(gate);
                        columns[3][0] = bits(x);
                        let test = match op {
                            Eq => x == old,
                            Less => x < old,
                            _ => x > old,
                        };
                        let replace = if gate { test } else { !(old < v) };
                        let expected = if replace { bits(v) } else { bits(old) };
                        assert_eq!(plan.run(real, &columns, bits(old), 1), expected);
                    }
                }
            }
        }
        // A state-dependent guard has an observable failure.
        state.push((9, Check(4, false)));
        code.nodes.push(code.nodes[4]);
        assert!(choice::Choice::prepare(&code, &state).is_none());
    }
}

#[test]
fn streaming_a_predicate_preserves_the_prefix_and_each_selected_word() {
    use Expr::*;
    let node = |op| Node {
        kind: Kind::Bit,
        op,
        exposed: false,
        uses: Uses {
            seed: false,
            row: false,
            item: true,
        },
    };
    let n = 4 * WIDTH + 17;
    let bits = |k| {
        (0..n)
            .map(|i| ((i >> k) & 1usize) as i64)
            .collect::<Vec<_>>()
    };
    let words = (0..n).map(|i| i64::MIN + i as i64).collect::<Vec<_>>();
    let mut code = Kernel {
        nodes: vec![
            Node {
                kind: Kind::Int,
                ..node(Item)
            },
            node(Column(0)),
        ],
        outputs: smallvec::smallvec![0, 1],
        fold: false,
        counts: (0, 0),
    };
    let mut grid = Grid {
        cols: Axis::Range(-17),
        rows: Axis::Range(0),
        columns: smallvec::smallvec![
            Cow::Owned(bits(0)),
            Cow::Owned(bits(1)),
            Cow::Owned(bits(2))
        ],
        height: 1,
        width: n,
    };
    let mut out = vec![87, -54];
    let mut expected = out.clone();
    let mut env = [0; real::SLOTS];
    compact::run(&code, &grid, &env, &mut out).unwrap();
    expected.extend((0..n).filter(|i| i & 1 != 0).map(|i| (i as i64) - 17));
    assert_eq!(out, expected);

    // If input zero is true take the inverse of input one;
    // otherwise compare input two with the current capture.
    code.nodes.extend(
        [
            Column(1),
            Column(2),
            Capture(0),
            Not(2),
            Binary(Arithmetic::Eq, 3, 4),
            Choose(1, 5, 6),
        ]
        .map(node),
    );
    code.outputs[1] = 7;
    grid.cols = Axis::Values(Cow::Borrowed(&words));
    for b in [0, 1] {
        env[0] = b;
        compact::run(&code, &grid, &env, &mut out).unwrap();
        for (i, &word) in words.iter().enumerate() {
            let keep = if i & 1 != 0 {
                i & 2 == 0
            } else {
                ((i >> 2) & 1) as i64 == b
            };
            if keep {
                expected.push(word);
            }
        }
        assert_eq!(out, expected);
    }
    code.nodes.push(node(Check(1, true)));
    assert!(compact::run(&code, &grid, &env, &mut out).is_none());
    assert_eq!(out, expected);
}

#[test]
fn threshold_selection_keeps_unordered_results_and_original_payload_bits() {
    use Arithmetic::*;
    use Expr::*;
    let node = |kind, op| Node {
        kind,
        op,
        exposed: false,
        uses: Uses {
            seed: false,
            row: false,
            item: true,
        },
    };
    let bits = |x: f64| x.to_bits() as i64;
    let reals = [
        bits(f64::NEG_INFINITY),
        bits(-1.0),
        bits(-0.0),
        bits(0.0),
        1,
        bits(f64::INFINITY),
        0x7ff8_0000_0000_1234,
        -1,
    ];
    let integers = [i64::MIN, -1, 0, 1, i64::MAX];
    for (kind, samples) in [(Kind::Int, &integers[..]), (Kind::Real, &reals[..])] {
        let data: Vec<_> = samples
            .iter()
            .copied()
            .cycle()
            .take(2 * WIDTH + 1)
            .collect();
        let grid = Grid {
            cols: Axis::Range(-125),
            rows: Axis::Range(0),
            columns: smallvec::smallvec![Cow::Borrowed(data.as_slice())],
            height: 1,
            width: data.len(),
        };
        for op in [Eq, Less, Greater] {
            for swap in [false, true] {
                let (a, b) = if swap { (2, 1) } else { (1, 2) };
                for &bound in samples {
                    let mut env = [0; real::SLOTS];
                    env[0] = bound;
                    for payload in [0, 1] {
                        let limit = if swap { Fixed(bound) } else { Capture(0) };
                        let mut code = Kernel {
                            nodes: vec![
                                node(Kind::Int, Item),
                                node(kind, Column(0)),
                                node(kind, limit),
                                node(Kind::Bit, Binary(op, a, b)),
                                node(Kind::Bit, Not(3)),
                                node(Kind::Bit, Fixed(1)),
                                node(Kind::Bit, Fixed(0)),
                                node(Kind::Bit, Choose(4, 5, 6)),
                            ],
                            outputs: smallvec::smallvec![payload, 7],
                            fold: false,
                            counts: (0, 0),
                        };
                        let mut out = vec![-88, 9];
                        let mut expected = out.clone();
                        for (i, &v) in data.iter().enumerate() {
                            let (x, y) = if swap { (bound, v) } else { (v, bound) };
                            if apply(kind, op, x, y) == Some(0) {
                                expected.push(if payload == 0 { i as i64 - 125 } else { v });
                            }
                        }
                        compact::run(&code, &grid, &env, &mut out).unwrap();
                        assert_eq!(out, expected);
                        code.nodes.push(node(Kind::Bit, Check(3, true)));
                        assert!(compact::run(&code, &grid, &env, &mut out).is_none());
                        assert_eq!(out, expected);
                    }
                }
            }
        }
    }
}

#[test]
fn a_count_checks_the_extreme_prefix_and_preserves_the_direction_of_comparisons() {
    use Arithmetic::*;
    use real::{Guarded, Op, Plan};
    let values = [
        0.0_f64,
        -0.0,
        1.0,
        -1.0,
        f64::NAN,
        f64::INFINITY,
        f64::NEG_INFINITY,
    ];
    for n in [1, 3, 4, 15, 127, 128, 129, 259] {
        let data: Vec<_> = values
            .iter()
            .cycle()
            .take(n)
            .map(|v| v.to_bits() as i64)
            .collect();
        let grid = Grid {
            columns: SmallVec::new(),
            rows: Axis::Range(0),
            cols: Axis::Values(Cow::Borrowed(&data)),
            height: 1,
            width: n,
        };
        for (op, choose, step) in [(Less, true, Add), (Greater, false, Sub), (Eq, false, Add)] {
            let (yes, no) = if choose { (5, 0) } else { (0, 5) };
            let plan = Guarded {
                code: Plan {
                    ops: Box::new([
                        Op::Literal(2, (-0.0f64).to_bits()),
                        Op::Binary(3, op, 2, 1),
                        Op::Integer(4, 3),
                        Op::Binary(5, step, 0, 4),
                        Op::Unless(3, 7),
                        Op::Copy(6, yes),
                        Op::Jump(8),
                        Op::Copy(6, no),
                    ]),
                    outputs: Box::new([6]),
                    tuple: false,
                },
                inputs: Box::new([]),
            };
            let mut code = Kernel::lower(
                &plan,
                &[Word::Unit; real::SLOTS],
                Some(Kind::Int),
                Kind::Real,
                None,
            )
            .unwrap();
            let delta = if step == Add { 3i64 } else { -3 };
            let expected = data.iter().fold(17, |s, &x| {
                let b = apply(Kind::Real, op, (-0.0f64).to_bits() as i64, x).unwrap();
                if (b != 0) == choose { s + delta } else { s }
            });
            let run = |k: &Kernel, seed| compact::conditional(k, &grid, &[0; real::SLOTS], seed);
            assert_eq!(run(&code, 17), Some(expected));
            let cap = if step == Add { i64::MAX } else { i64::MIN };
            let edge = cap - delta * n as i64;
            assert_eq!(run(&code, edge), Some(edge + (expected - 17)));
            assert!(run(&code, edge + delta.signum()).is_none());
            let mut dead = code.nodes[0];
            dead.op = Expr::Check(3, false);
            code.nodes.push(dead);
            assert!(run(&code, 17).is_none());
        }
    }
}

#[test]
fn a_masked_update_preserves_the_operand_order_and_the_unselected_bits() {
    use Arithmetic::*;
    use real::{Guarded, Op, Plan};
    for (kind, op) in [
        (Kind::Real, Sub),
        (Kind::Real, Div),
        (Kind::Int, Sub),
        (Kind::Int, Add),
    ] {
        for reverse in [false, true] {
            for when in [false, true] {
                let (x, y) = if reverse { (1, 0) } else { (0, 1) };
                let (yes, no) = if when { (4, 0) } else { (0, 4) };
                let limit = if kind == Kind::Real {
                    Op::Literal(2, 0)
                } else {
                    Op::Integer(2, 0)
                };
                let plan = Guarded {
                    code: Plan {
                        ops: Box::new([
                            limit,
                            Op::Binary(3, Greater, 1, 2),
                            Op::Unless(3, 6),
                            Op::Binary(4, op, x, y),
                            Op::Copy(5, yes),
                            Op::Jump(7),
                            Op::Copy(5, no),
                        ]),
                        outputs: Box::new([5]),
                        tuple: false,
                    },
                    inputs: Box::new([]),
                };
                let code = Kernel::lower(&plan, &[Word::Unit; real::SLOTS], Some(kind), kind, None)
                    .unwrap();
                let data: Vec<_> = (0..521)
                    .map(|i| {
                        if kind == Kind::Real {
                            [-0.0f64, 0.0, 0.5, -3.0, f64::NAN, 1.0][i % 6].to_bits() as i64
                        } else {
                            i as i64 % 7 - 3
                        }
                    })
                    .collect();
                let grid = Grid {
                    cols: Axis::Values(Cow::Borrowed(&data)),
                    rows: Axis::Range(0),
                    height: 1,
                    width: data.len(),
                    columns: SmallVec::new(),
                };
                let start = if kind == Kind::Real {
                    (-0.0f64).to_bits() as i64
                } else {
                    113
                };
                let expected = data.iter().try_fold(start, |old, &v| {
                    let next = if reverse {
                        apply(kind, op, v, old)
                    } else {
                        apply(kind, op, old, v)
                    }?;
                    Some(if (apply(kind, Greater, v, 0)? != 0) == when {
                        next
                    } else {
                        old
                    })
                });
                assert_eq!(
                    Workspace::default()
                        .run(
                            &code,
                            &grid,
                            &[0; real::SLOTS],
                            scalar(start),
                            &mut Vec::new()
                        )
                        .map(|s| s[0]),
                    expected
                );
            }
        }
    }
}

#[test]
fn masked_arithmetic_normalizes_only_an_updated_nan() {
    let seed = 0xfff8_0000_1234_5678_u64 as i64;
    for when in [false, true] {
        for reverse in [false, true] {
            for op in [
                Arithmetic::Add,
                Arithmetic::Sub,
                Arithmetic::Mul,
                Arithmetic::Div,
            ] {
                for active in [false, true] {
                    let off = i64::from(!when);
                    let flags = [off, off ^ i64::from(active), off];
                    let values = [1.0f64.to_bits() as i64; 3];
                    let result = ordered::Real::Masked {
                        values: &values,
                        flags: &flags,
                        when,
                    }
                    .run(op, reverse, seed);
                    assert_eq!(
                        result,
                        Some(if active {
                            f64::NAN.to_bits() as i64
                        } else {
                            seed
                        })
                    );
                }
            }
        }
    }
    assert_eq!(
        masked_integer(Arithmetic::Add, false, i64::MAX, &[1], &[0], true),
        None
    );
    assert_eq!(
        masked_integer(Arithmetic::Sub, true, i64::MIN, &[0], &[0], true),
        None
    );
}

#[test]
fn index_sums_cover_both_offsets_and_the_speculative_candidate() {
    use Arithmetic::*;
    use real::{
        Guarded, Op, Plan,
        inputs::{Input, Kind::Column, Path},
    };
    for n in [1, 3, 4, 127, 128, 129, 257] {
        let data: Vec<_> = [0.0_f64, -0.0, 1.5, -1.0, f64::NAN, f64::INFINITY]
            .into_iter()
            .cycle()
            .take(n)
            .map(|x| x.to_bits() as i64)
            .collect();
        for (op, choose, step) in [(Less, true, Add), (Eq, false, Add), (Greater, false, Sub)] {
            let (yes, no) = if choose { (5, 0) } else { (0, 5) };
            let plan = Guarded {
                inputs: Box::new([Input {
                    path: Path::Up(0),
                    kind: Column(2, None),
                }]),
                code: Plan {
                    ops: Box::new([
                        Op::Literal(3, (-0.0_f64).to_bits()),
                        Op::Binary(4, op, 3, 2),
                        Op::Binary(5, step, 0, 1),
                        Op::Unless(4, 6),
                        Op::Copy(6, yes),
                        Op::Jump(7),
                        Op::Copy(6, no),
                    ]),
                    outputs: Box::new([6]),
                    tuple: false,
                },
            };
            let mut env = [Word::Unit; real::SLOTS];
            env[2] = Word::Float(0);
            let code = Kernel::lower(&plan, &env, Some(Kind::Int), Kind::Int, None).unwrap();
            let run = |first, seed| {
                let grid = Grid {
                    columns: smallvec::smallvec![Cow::Borrowed(&data[..])],
                    rows: Axis::Range(0),
                    cols: Axis::Range(first),
                    height: 1,
                    width: n,
                };
                compact::conditional(&code, &grid, &[0; real::SLOTS], seed)
            };
            for first in [-300i64, -32, 0, 37] {
                let expected = data.iter().enumerate().fold(13, |s, (i, &x)| {
                    let hit = apply(Kind::Real, op, (-0.0_f64).to_bits() as i64, x).unwrap() != 0;
                    if hit == choose {
                        apply(Kind::Int, step, s, first + i as i64).unwrap()
                    } else {
                        s
                    }
                });
                assert_eq!(run(first, 13), Some(expected));
            }
            assert_eq!(run(i64::MIN, 0), None);
            assert_eq!(run(7, i64::MAX), None);
            assert_eq!(run(-7, i64::MIN), None);
            if n > 1 {
                assert_eq!(run(i64::MAX, 0), None);
                assert_eq!(run(i64::MAX / 2 + 1, 0), None);
            }
        }
    }
}

#[test]
fn tested_folds_keep_the_original_seed_and_use_the_tested_column() {
    use Arithmetic::*;
    use real::{
        Guarded, Op, Plan,
        inputs::{Input, Kind::Column, Path},
    };

    let nan = 0x7ff8_0000_0000_1321;
    for n in [1, 3, 4, 127, 128, 129, 257] {
        let data: Vec<_> = [
            -0.0_f64,
            0.0,
            1.25,
            -3.0,
            f64::INFINITY,
            f64::NAN,
            0.1,
            f64::NEG_INFINITY,
            f64::from_bits(1),
        ]
        .into_iter()
        .cycle()
        .take(n)
        .map(|x| x.to_bits() as i64)
        .collect();
        let other = vec![1.0_f64.to_bits() as i64; n];
        for (cmp, when, op, reverse) in [
            (Less, true, Add, false),
            (Greater, true, Sub, false),
            (Eq, false, Add, true),
            (Greater, false, Add, false),
            (Eq, true, Sub, true),
            (Greater, false, Div, false),
            (Eq, false, Mul, true),
        ] {
            let (yes, no) = if when { (6, 0) } else { (0, 6) };
            let (x, y) = if reverse { (3, 0) } else { (0, 3) };
            let plan = Guarded {
                inputs: Box::new([2, 3].map(|pos| Input {
                    path: Path::Up(u32::from(pos)),
                    kind: Column(pos, None),
                })),
                code: Plan {
                    ops: Box::new([
                        Op::Literal(4, (-0.0_f64).to_bits()),
                        Op::Binary(5, cmp, 4, 2),
                        Op::Binary(6, op, x, y),
                        Op::Unless(5, 6),
                        Op::Copy(7, yes),
                        Op::Jump(7),
                        Op::Copy(7, no),
                    ]),
                    outputs: Box::new([7]),
                    tuple: false,
                },
            };
            let mut env = [Word::Unit; real::SLOTS];
            env[2] = Word::Float(0);
            env[3] = Word::Float(0);
            let code = Kernel::lower(&plan, &env, Some(Kind::Real), Kind::Int, None).unwrap();
            let run = |xs: &[i64], seed| {
                let grid = Grid {
                    columns: smallvec::smallvec![Cow::Borrowed(&data[..]), Cow::Borrowed(xs)],
                    rows: Axis::Range(0),
                    cols: Axis::Range(0),
                    height: 1,
                    width: n,
                };
                compact::conditional(&code, &grid, &[0; real::SLOTS], seed)
            };
            assert_eq!(run(&other, 0), None);
            for seed in [nan, (-0.0_f64).to_bits() as i64, 0.25_f64.to_bits() as i64] {
                let expected = data.iter().fold(seed, |s, &x| {
                    let hit = real_word(cmp, (-0.0_f64).to_bits() as i64, x) != 0;
                    if hit != when {
                        s
                    } else if reverse {
                        real_word(op, x, s)
                    } else {
                        real_word(op, s, x)
                    }
                });
                assert_eq!(run(&data, seed), Some(expected));
            }
        }
    }
}

#[test]
fn integer_add_checks_each_prefix_including_the_tail() {
    assert_eq!(reduce(Kind::Int, Arithmetic::Add, false, 5, &[]), Some(5));
    for n in 1..=WIDTH {
        let mut xs = vec![0; n];
        for i in 0..n {
            for (seed, delta) in [(i64::MAX, 1), (i64::MIN, -1)] {
                xs[i] = delta;
                if i + 1 < n {
                    xs[i + 1] = -delta; // The next term would cancel the overflow.
                }
                for reverse in [false, true] {
                    for start in [seed, seed - delta] {
                        assert_eq!(
                            reduce(Kind::Int, Arithmetic::Add, reverse, start, &xs),
                            xs.iter().copied().try_fold(start, i64::checked_add),
                            "n={n}, i={i}, start={start}, reverse={reverse}"
                        );
                    }
                }
            }
            xs[i..].fill(0);
        }
    }
}
