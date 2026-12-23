use super::*;
use real::{Guarded, Op, Plan};

fn plan(ops: Vec<Op>, seed: Option<Kind>, output: Slot) -> Kernel {
    Kernel::lower(
        &Guarded {
            code: Plan {
                ops: ops.into_boxed_slice(),
                outputs: Box::new([output]),
                tuple: false,
            },
            inputs: Box::new([]),
        },
        &[Word::Unit; real::SLOTS],
        seed,
        Kind::Int,
        None,
    )
    .unwrap()
}

fn axis(first: i64, width: usize) -> Grid<'static> {
    Grid {
        cols: Axis::Range(first),
        rows: Axis::Range(0),
        columns: SmallVec::new(),
        width,
        height: 1,
    }
}

#[test]
fn integer_moments_match_each_value_in_a_shifted_window() {
    for first in [-129, -3, 0, 1, 150] {
        let x = Form::index(first);
        let q = x
            .mul(x)
            .unwrap()
            .add(x, true)
            .unwrap()
            .mul(Form::real(0.0625f64.to_bits() as i64).unwrap())
            .unwrap();
        for n in [1, 2, 10, 129, 513, 2001] {
            for start in [0, n / 2, n - 1] {
                let value = q.total(start, n).unwrap().bits().unwrap();
                let mut expected = 0.0f64;
                for i in start..n {
                    let j = (first + i as i64) as f64;
                    expected += (j * j - j) * 0.0625;
                }
                assert_eq!(value, expected.to_bits() as i64);
                assert_eq!(
                    q.offset(start).unwrap().total(0, n - start).unwrap(),
                    q.total(start, n).unwrap()
                );
            }
        }
    }
}

#[test]
fn accepted_steps_have_the_same_bits_as_each_ordered_update() {
    let columns = Columns::default();
    let mut workspace = portable::Workspace::default();
    let env = [0; real::SLOTS];
    for factor in [
        f64::from_bits(1),
        f64::MIN_POSITIVE,
        -0.5,
        0.0,
        13.0,
        0.1,
        1.0e300,
        f64::INFINITY,
        f64::NAN,
    ] {
        let code = plan(
            vec![
                Op::Cast(2, 1, Base::Float),
                Op::Literal(3, factor.to_bits()),
                Op::Binary(4, Arithmetic::Mul, 2, 3),
                Op::Binary(5, Arithmetic::Add, 0, 4),
            ],
            Some(Kind::Real),
            5,
        );
        for first in [-301, -1, 0, 1, 202, (1 << 53) - 2] {
            for n in [1, 27, 128, 529] {
                let grid = axis(first, n);
                for seed in [0.0f64, -0.0, -8.0, (1_u64 << 53) as f64, 1.0e30] {
                    let init = scalar(seed.to_bits() as i64);
                    let result = columns.fold(&code, &grid, &env, init);
                    if seed.to_bits() == 0
                        && first == -1
                        && (factor == -0.5 || factor == f64::from_bits(1))
                    {
                        assert!(result.is_some(), "{factor} {first} {n} {seed}");
                    }
                    if seed.to_bits() == (-0.0f64).to_bits() || !factor.is_finite() {
                        assert!(result.is_none());
                    }
                    if let Some(fast) = result {
                        let ordered = workspace
                            .run(&code, &grid, &env, init, &mut Vec::new())
                            .unwrap();
                        assert_eq!(fast, ordered, "{factor} {first} {n} {seed}");
                    }
                }
            }
        }
    }
}

#[test]
fn a_fact_is_owned_by_one_live_column_and_checks_the_scalar_prefix() {
    let mut columns = Columns::default();
    let code = plan(vec![Op::Cast(1, 0, Base::Float)], None, 1);
    let grid = axis(-3, 523);
    let env = [0; real::SLOTS];
    let values = (-20..520)
        .map(|i| (i as f64).to_bits() as i64)
        .collect::<Vec<_>>();
    let list = V::packed(Base::Float, values.clone(), None);
    let series = columns.describe(&code, &grid, &env, &values[..17]).unwrap();
    let mut materialized = values[..17].to_vec();
    series.fill(&mut materialized).unwrap();
    assert_eq!(materialized, values);
    columns
        .record(&list, Some(series), &code, &grid, &env)
        .unwrap();
    let (Source::Reals(xs), _) = Source::from(&list).unwrap() else {
        panic!()
    };
    let mut end = 300;
    assert_eq!(
        columns.read(&xs[41..], 0, 5, &mut end, &mut Terms::new(0)),
        Some(Form::index(21))
    );
    assert_eq!(
        columns.read(&values, 0, 5, &mut end, &mut Terms::new(0)),
        None
    );
    drop(list);
    assert!(columns.0[0].owner.upgrade().is_none());
    let mut wrong = values;
    wrong[16] = 3.0f64.to_bits() as i64;
    assert!(columns.describe(&code, &grid, &env, &wrong[..17]).is_none());
}

#[test]
fn a_late_uncertain_zero_never_commits_a_partial_map() {
    let mut series = Series(vec![
        Piece {
            end: 100,
            value: Form::constant(0),
            positive_zero: true,
        },
        Piece {
            end: 201,
            value: Form::index(-173),
            positive_zero: false,
        },
    ]);
    let mut out = vec![0; 17];
    assert!(series.fill(&mut out).is_none());
    assert_eq!(out, vec![0; 17]);
    series.0[1].positive_zero = true;
    series.fill(&mut out).unwrap();
    assert_eq!(out.len(), 201);
    for (i, &v) in out.iter().enumerate() {
        let expected = if i < 100 { 0.0 } else { i as f64 - 173.0 };
        assert_eq!(v, expected.to_bits() as i64);
    }
}

#[test]
fn affine_materialization_preserves_extreme_exponents_and_reversed_axes() {
    for first in [-763, -1, 0, 509] {
        for delta in [f64::from_bits(1), -0.0625, 8.0, 1.0 / 1024.0] {
            let value = Form::index(first)
                .mul(Form::real(delta.to_bits() as i64).unwrap())
                .unwrap();
            value.bound(911, &ZERO).unwrap();
            let series = Series(vec![Piece {
                end: 911,
                value,
                positive_zero: true,
            }]);
            let mut out = Vec::new();
            series.fill(&mut out).unwrap();
            assert_eq!(out.len(), 911);
            for (i, &v) in out.iter().enumerate() {
                let expected = 0.0 + (first + i as i64) as f64 * delta;
                assert_eq!(v, expected.to_bits() as i64);
            }
        }
    }
}

#[test]
fn lane_boundaries_preserve_every_tail_and_negative_subnormal() {
    for unit in [0.125, f64::from_bits(1), -f64::MIN_POSITIVE, -1.0] {
        let xs = (0..543)
            .map(|i| (f64::from(i * 113 % 29 - 11) * unit).to_bits() as i64)
            .collect::<Vec<_>>();
        let ys = (0..543)
            .map(|i| f64::from(i % 7 - 4).to_bits() as i64)
            .collect::<Vec<_>>();
        let apply = |bits: i64| f64::from_bits(bits as u64);
        for start in [0, 1, 7, 9, 21] {
            for len in (0..18).chain(123..140).chain(501..522) {
                let rows = start..start + len;
                let seed = 7.0 * unit;
                let expected = rows.clone().fold(seed, |v, i| v + apply(xs[i]));
                let weighted = rows
                    .clone()
                    .fold(seed, |v, i| v + apply(xs[i]) * apply(ys[i]));
                let seed = seed.to_bits() as i64;
                assert_eq!(
                    Term::Column(&xs).add_to(seed, rows.clone()),
                    Some(expected.to_bits() as i64)
                );
                assert_eq!(
                    Term::Product(&xs, &ys).add_to(seed, rows),
                    Some(weighted.to_bits() as i64)
                );
            }
        }
    }
}

#[test]
fn rounded_map_checks_both_affine_operands_before_writing_the_suffix() {
    use Arithmetic::*;
    let columns = Columns::default();
    let env = [0; real::SLOTS];
    let code = |op, scale: f64| {
        plan(
            vec![
                Op::Cast(1, 0, Base::Float),
                Op::Literal(2, 1.0f64.to_bits()),
                Op::Binary(3, Add, 1, 2),
                Op::Literal(4, scale.to_bits()),
                Op::Binary(5, op, 4, 3),
            ],
            None,
            5,
        )
    };
    for op in [Add, Sub, Mul, Div] {
        for a in [0.0, 1.0, -1.25, f64::from_bits(3), 1.0e300] {
            let code = code(op, a);
            for n in [1, 127, 128, 135, 517] {
                let grid = axis(-3, n);
                let mut expected = vec![99, 21];
                let mut got = expected.clone();
                portable::Workspace::default()
                    .run(&code, &grid, &env, scalar(0), &mut expected)
                    .unwrap();
                let (op, inputs) = columns.operands(&code, &grid, &env).unwrap();
                portable::map(op, inputs, &mut got);
                assert_eq!(got, expected);
            }
        }
    }
    // A possible negative zero cannot be reconstructed from a polynomial.
    assert!(
        columns
            .operands(&code(Div, -0.0), &axis(-3, 8), &env)
            .is_none()
    );
    // Nor may an inexact conversion be cancelled out symbolically.
    assert!(
        columns
            .operands(&code(Div, 1.0), &axis(1 << 53, 8), &env)
            .is_none()
    );
    let dead = plan(
        vec![
            Op::Integer(2, i64::MAX),
            Op::Binary(3, Add, 0, 2),
            Op::Cast(4, 0, Base::Float),
            Op::Binary(5, Div, 4, 4),
        ],
        None,
        5,
    );
    assert!(columns.operands(&dead, &axis(1, 8), &env).is_none());
}
