use super::*;
use real::{Guarded, Op, Plan};

#[test]
fn carried_fields_read_the_old_values_across_both_loop_edges() {
    // (a,b,c,d) <- (b+x, a, c, x). Includes a swap, an unchanged
    // field, and an output that never reads the accumulator.
    let plan = Guarded {
        code: Plan {
            ops: Box::new([Op::Binary(5, Arithmetic::Add, 1, 4)]),
            outputs: Box::new([5, 0, 2, 4]),
            tuple: true,
        },
        inputs: Box::new([]),
    };
    let kernel = Kernel::lower_fields(
        &plan,
        &[Word::Unit; real::SLOTS],
        &[Kind::Int; MAX_FIELDS],
        Kind::Int,
        None,
    )
    .unwrap();
    let exe = Executable::new(&kernel, [false, true]).unwrap();
    let mut portable = portable::Workspace::default();
    let seed = [1, 73, -9, 12];
    let env = [0; real::SLOTS];
    for n in [1, 7, 127, 128, 129] {
        let data = (0..n).map(i64::from).collect::<Vec<_>>();
        let grid = Grid {
            columns: SmallVec::new(),
            rows: Axis::Range(0),
            cols: Axis::Values(Cow::Borrowed(&data)),
            height: 5,
            width: data.len(),
        };
        let expected = data
            .iter()
            .cycle()
            .take(data.len() * 5)
            .fold(seed, |[a, b, c, _], &x| [b + x, a, c, x]);
        let mut out = vec![777];
        assert_eq!(
            portable.run(&kernel, &grid, &env, seed, &mut out),
            Some(expected)
        );
        assert_eq!(exe.run(&grid, &env, seed, &mut out), Some(expected));
        assert_eq!(out, [777]);
    }
}

fn map(src: u8, ops: Vec<Op>, item: Kind, input: &[i64]) -> Option<Vec<i64>> {
    let plan = Guarded {
        code: Plan {
            ops: ops.into_boxed_slice(),
            outputs: Box::new([src]),
            tuple: false,
        },
        inputs: Box::new([]),
    };
    let kernel = Kernel::lower(&plan, &[Word::Unit; real::SLOTS], None, item, None).unwrap();
    let grid = Grid {
        columns: SmallVec::new(),
        rows: Axis::Range(0),
        cols: Axis::Values(Cow::Borrowed(input)),
        height: 1,
        width: input.len(),
    };
    let executable = Executable::new(&kernel, [false, true]).unwrap();
    let mut output = vec![111, 222];
    let result = executable.run(&grid, &[0; real::SLOTS], scalar(0), &mut output);
    assert_eq!(&output[..2], &[111, 222]);
    if result.is_none() {
        assert_eq!(output.len(), 2);
    }
    let mut portable = vec![];
    let reference = portable::Workspace::default().run(
        &kernel,
        &grid,
        &[0; real::SLOTS],
        scalar(0),
        &mut portable,
    );
    assert_eq!(reference, result);
    result?;
    assert_eq!(portable, &output[2..]);
    Some(portable)
}

#[test]
fn signed_zero_and_canonical_nan_survive_native_arithmetic() {
    let bits = |x: f64| x.to_bits() as i64;
    let spellings = [
        bits(-0.0),
        bits(0.0),
        bits(f64::INFINITY),
        bits(f64::from_bits(0xfff8_1234_5678_9abc)),
    ];
    let ops = vec![
        Op::Literal(1, (-1.0f64).to_bits()),
        Op::Binary(2, Arithmetic::Mul, 0, 1),
    ];
    assert_eq!(
        map(2, ops, Kind::Real, &spellings).unwrap(),
        [
            bits(0.0),
            bits(-0.0),
            bits(f64::NEG_INFINITY),
            bits(f64::NAN)
        ]
    );
}

#[test]
fn only_exact_conversions_enter_the_machine_loop() {
    let cast = |xs: &[i64]| map(1, vec![Op::Cast(1, 0, Base::Float)], Kind::Int, xs);
    let edge = 1i64 << 53;
    let xs = [-edge, -1, 0, edge];
    assert_eq!(cast(&xs).unwrap(), xs.map(|x| (x as f64).to_bits() as i64));
    for v in [i64::MIN, -edge - 1, edge + 1, i64::MAX] {
        assert!(cast(&[2, 3, v, 4]).is_none());
    }
}

#[test]
fn replay_invariant_and_row_work_with_current_arguments_only() {
    use real::inputs::{Input, Kind::Value, Path};
    let plan = Guarded {
        inputs: Box::new([
            Input {
                path: Path::Up(0),
                kind: Value(1),
            },
            Input {
                path: Path::Up(1),
                kind: Value(2),
            },
        ]),
        code: Plan {
            ops: Box::new([
                Op::Integer(3, 1),
                Op::Binary(4, Arithmetic::Add, 2, 3),
                Op::Binary(5, Arithmetic::Mul, 1, 4),
                Op::Binary(6, Arithmetic::Add, 0, 5),
            ]),
            outputs: Box::new([6]),
            tuple: false,
        },
    };
    let kernel = Kernel::lower(
        &plan,
        &[Word::Int(0); real::SLOTS],
        None,
        Kind::Int,
        Some(0),
    )
    .unwrap();
    let native = Executable::new(&kernel, [true, true]).unwrap();
    let mut out = vec![-7];
    let mut run = |k: i64, last: i64, end: i64, expected: &[i64]| {
        let rows = [2, last];
        let cols = [-3, 0, end];
        let grid = Grid {
            columns: SmallVec::new(),
            rows: Axis::Values(Cow::Borrowed(&rows)),
            cols: Axis::Values(Cow::Borrowed(&cols)),
            height: rows.len(),
            width: cols.len(),
        };
        let mut env = [0; real::SLOTS];
        env[2] = k;
        let result = native.run(&grid, &env, scalar(0), &mut out);
        assert_eq!(result.is_some(), !expected.is_empty());
        assert_eq!(out[0], -7);
        assert_eq!(&out[1..], expected);
        out.truncate(1);
    };
    run(2, 4, 7, &[3, 6, 13, 9, 12, 19]);
    run(i64::MAX, 4, 7, &[]);
    run(2, i64::MAX, 7, &[]);
    run(2, 4, i64::MAX - 9, &[]);
    run(-3, 3, 5, &[-7, -4, 1, -9, -6, -1]);
}

#[test]
fn a_selected_input_keeps_its_nan_and_a_computed_result_does_not() {
    // x == x ? x - x : x. In particular Inf - Inf must be canonical
    // and an unselected invalid operation cannot change the input bits.
    let inputs = [
        f64::from_bits(0xfff8_0000_0000_2143),
        f64::from_bits(0x7ff0_0000_0000_5678),
        f64::INFINITY,
        -0.,
    ]
    .map(|x| x.to_bits() as i64);
    let ops = vec![
        Op::Binary(1, Arithmetic::Eq, 0, 0),
        Op::Unless(1, 5),
        Op::Binary(2, Arithmetic::Sub, 0, 0),
        Op::Copy(3, 2),
        Op::Jump(6),
        Op::Copy(3, 0),
    ];
    assert_eq!(
        map(3, ops, Kind::Real, &inputs).unwrap(),
        [inputs[0], inputs[1], f64::NAN.to_bits() as i64, 0]
    );
}

#[test]
fn both_kinds_of_loop_edge_match_each_individual_real_operation() {
    let words = [
        -0.,
        0.,
        1.,
        f64::from_bits(1),
        -3.,
        f64::MAX,
        f64::INFINITY,
        f64::NEG_INFINITY,
        f64::from_bits(0xfff8_1234_1234_1234),
    ]
    .map(|x| x.to_bits() as i64);
    let env = [0; real::SLOTS];
    for first in [0, 3] {
        let plan = Guarded {
            code: Plan {
                ops: Box::new([
                    Op::Binary(3, Arithmetic::Sub, 0, 2),
                    Op::Binary(4, Arithmetic::Div, 3, 1),
                ]),
                outputs: Box::new([first, 4]),
                tuple: true,
            },
            inputs: Box::new([]),
        };
        let kernel = Kernel::lower_fields(
            &plan,
            &[Word::Unit; real::SLOTS],
            &[Kind::Real; 2],
            Kind::Real,
            None,
        )
        .unwrap();
        assert_eq!(emit::Values::new(&kernel).at_exit, first == 3);
        let exe = Executable::new(&kernel, [false, true]).unwrap();
        let mut vm = portable::Workspace::default();
        for &x in &words {
            for &y in &words {
                let seed = [x, y, 0, 0];
                for n in 1..=words.len() {
                    let grid = Grid {
                        columns: SmallVec::new(),
                        rows: Axis::Range(0),
                        cols: Axis::Values(Cow::Borrowed(&words[..n])),
                        height: 2,
                        width: n,
                    };
                    let mut buffer = Vec::new();
                    let expected = vm.run(&kernel, &grid, &env, seed, &mut buffer).unwrap();
                    assert_eq!(exe.run(&grid, &env, seed, &mut buffer), Some(expected));
                }
            }
        }
    }
}

#[test]
fn imported_columns_are_checked_and_reloaded_on_each_entry() {
    use real::inputs::{Input, Kind as Binding, Path};
    let plan = Guarded {
        code: Plan {
            ops: Box::new([Op::Binary(3, Arithmetic::Sub, 1, 2)]),
            outputs: Box::new([3]),
            tuple: false,
        },
        inputs: Box::new([
            Input {
                path: Path::Global(0),
                kind: Binding::Column(1, None),
            },
            Input {
                path: Path::Up(0),
                kind: Binding::Column(2, None),
            },
        ]),
    };
    let kernel = Kernel::lower(&plan, &[Word::Int(0); real::SLOTS], None, Kind::Int, None).unwrap();
    let exe = Executable::new(&kernel, [false; 2]).unwrap();
    let mut out = vec![91];
    let mut grid = Grid {
        rows: Axis::Range(0),
        cols: Axis::Range(-5),
        height: 1,
        width: 3,
        columns: SmallVec::new(),
    };
    let run = |g: &Grid, data: &mut Vec<i64>| exe.run(g, &[0; real::SLOTS], scalar(0), data);
    assert!(run(&grid, &mut out).is_none());
    grid.columns.push(Cow::Borrowed(&[7, 4, -1]));
    grid.columns.push(Cow::Borrowed(&[9, 1]));
    assert!(run(&grid, &mut out).is_none());
    assert_eq!(out, [91]);
    grid.columns[1] = Cow::Borrowed(&[1, 2, 3]);
    run(&grid, &mut out).unwrap();
    grid.columns.swap(0, 1);
    run(&grid, &mut out).unwrap();
    assert_eq!(out, [91, 6, 2, -4, -6, -2, 4]);
}

#[test]
fn a_mask_commits_only_the_selected_prefix_across_row_boundaries() {
    // Each row visits the same range, including a final partial
    // block. The final input word can remain unselected.
    let plan = Guarded {
        code: Plan {
            ops: Box::new([Op::Integer(1, 2), Op::Binary(2, Arithmetic::Less, 0, 1)]),
            outputs: Box::new([0, 2]),
            tuple: true,
        },
        inputs: Box::new([]),
    };
    let code = Kernel::lower(&plan, &[Word::Unit; real::SLOTS], None, Kind::Int, None).unwrap();
    let exe = Executable::new(&code, [false, false]).unwrap();
    for base in [-516, -2, 1, 2, 75] {
        let grid = Grid {
            rows: Axis::Range(0),
            cols: Axis::Range(base),
            height: 5,
            width: 259,
            columns: SmallVec::new(),
        };
        let expected = [11, -7]
            .into_iter()
            .chain((0..5).flat_map(|_| (base..base + 259).filter(|&i| i < 2)))
            .collect::<Vec<_>>();
        let mut a = vec![11, -7];
        let mut b = a.clone();
        exe.run(&grid, &[0; real::SLOTS], scalar(0), &mut a)
            .unwrap();
        portable::Workspace::default()
            .run(&code, &grid, &[0; real::SLOTS], scalar(0), &mut b)
            .unwrap();
        assert_eq!(a, expected);
        assert_eq!(b, expected);
    }
}

#[test]
fn signed_quotients_and_remainders_guard_traps_inside_the_machine_loop() {
    use real::IntegerDivision::{Quotient, Remainder};
    // A late failure must also leave the existing prefix untouched.
    for op in [Quotient, Remainder] {
        let by = |d, nums: &[i64]| {
            map(
                2,
                vec![Op::Integer(1, d), Op::DivideInt(2, op, 0, 1)],
                Kind::Int,
                nums,
            )
        };
        for d in [-37, -1, 1, 37] {
            let nums = [i64::MIN + 1, -88, -1, 0, 1, 93, i64::MAX];
            let expected = nums.map(|x| match op {
                Quotient => x / d,
                Remainder => x % d,
            });
            assert_eq!(by(d, &nums).unwrap(), expected);
        }
        assert!(by(0, &[9, 7]).is_none());
        for d in [i64::MIN, -2, 1, i64::MAX] {
            let nums = [i64::MIN, -1, 0, 1, i64::MAX];
            let expected = nums.map(|x| match op {
                Quotient => x / d,
                Remainder => x % d,
            });
            assert_eq!(by(d, &nums).unwrap(), expected);
        }
        assert!(by(-1, &[9, 7, i64::MIN, 4]).is_none());
        assert!(
            map(
                2,
                vec![Op::Integer(1, 55), Op::DivideInt(2, op, 1, 0)],
                Kind::Int,
                &[9, 7, 0, 4]
            )
            .is_none()
        );
    }
}

#[test]
fn math_calls_share_all_result_bits_with_the_scalar_implementation() {
    use real::FloatMethod::*;
    let xs = [
        0.0,
        -0.0,
        1.0,
        -1.0,
        2.5,
        3.5,
        -2.5,
        0.5,
        -0.75,
        f64::MAX,
        f64::from_bits(1),
        f64::INFINITY,
        f64::NEG_INFINITY,
        f64::from_bits(0xfff8_0000_0000_2143),
        f64::from_bits(0x7ff0_0000_0000_5678),
    ];
    let data: Vec<_> = xs
        .into_iter()
        .cycle()
        .take(263)
        .map(|v| v.to_bits() as i64)
        .collect();
    for method in [
        Sqrt, Exp, Ln, Sin, Cos, Tan, Abs, Floor, Ceil, Round, Pow, Atan2,
    ] {
        let ys: &[f64] = if method.arity() == 1 {
            &[0.]
        } else {
            &[0., -0., 0.5, 3., f64::INFINITY, f64::NEG_INFINITY]
        };
        for &y in ys {
            let ops = vec![Op::Literal(1, y.to_bits()), Op::Math(2, method, 0, 1)];
            let answer = map(2, ops, Kind::Real, &data).unwrap();
            for (&x, &value) in data.iter().zip(&answer) {
                let x = f64::from_bits(x as u64);
                let expected = method.run(|i| [x, y].get(i).copied()).unwrap();
                assert_eq!(value as u64, expected.to_bits(), "{x:?} {method:?} {y:?}");
            }
        }
    }
}
