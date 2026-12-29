use super::*;
use real::{
    Guarded, Op, Plan,
    inputs::{Input as Binding, Kind as Bound, Path},
};

fn kernel(inner: Arithmetic, outer: Option<(Arithmetic, bool)>) -> Kernel {
    let mut ops = vec![Op::Binary(4, inner, 2, 3)];
    if let Some((op, reverse)) = outer {
        let (x, y) = if reverse { (4, 0) } else { (0, 4) };
        ops.push(Op::Binary(5, op, x, y));
    }
    build(ops, outer.is_some())
}

fn build(ops: Vec<Op>, fold: bool) -> Kernel {
    let plan = Guarded {
        code: Plan {
            ops: ops.into_boxed_slice(),
            outputs: Box::new([if fold { 5 } else { 4 }]),
            tuple: false,
        },
        inputs: Box::new([
            Binding {
                path: Path::Global(0),
                kind: Bound::Column(2, None),
            },
            Binding {
                path: Path::Global(1),
                kind: Bound::Column(3, None),
            },
        ]),
    };
    Kernel::lower(
        &plan,
        &[Word::Float(0); real::SLOTS],
        fold.then_some(Kind::Real),
        Kind::Int,
        None,
    )
    .unwrap()
}

fn grid<'a>(left: &'a [i64], right: &'a [i64]) -> Grid<'a> {
    Grid {
        rows: Axis::Range(0),
        cols: Axis::Range(0),
        height: 1,
        width: left.len(),
        columns: [Cow::Borrowed(left), Cow::Borrowed(right)]
            .into_iter()
            .collect(),
    }
}

#[test]
fn a_product_rounds_before_adding_the_old_value() {
    let code = kernel(Arithmetic::Mul, Some((Arithmetic::Add, false)));
    let d = 2.0_f64.powi(-27);
    let left = [(1.0 + d).to_bits() as i64];
    let right = [(1.0 - d).to_bits() as i64];
    let seed = scalar((-1.0f64).to_bits() as i64);
    let result = run(
        &code,
        &grid(&left, &right),
        &[0; real::SLOTS],
        seed,
        &mut Vec::new(),
    );
    assert_ne!((1.0 + d).mul_add(1.0 - d, -1.0), 0.0);
    assert_eq!(result, Some(scalar(0)));
}

#[test]
fn packed_results_keep_operation_order_and_canonical_nan_bits() {
    use Arithmetic::*;
    let xs = [
        1.0f64,
        -0.0,
        0.25,
        5.0,
        -7.75,
        f64::INFINITY,
        f64::from_bits(0xfff8_0000_0000_002a),
    ]
    .map(|x| x.to_bits() as i64);
    let ys = [0.5f64, -7.5, 1.5, -1.0, -0.0, -1.0, 0.0].map(|x| x.to_bits() as i64);
    let env = [0; real::SLOTS];
    let seed = scalar((0.75f64).to_bits() as i64);
    for inner in [Add, Sub, Mul, Div] {
        let values: Vec<_> = xs
            .iter()
            .zip(ys)
            .map(|(&x, y)| real_word(inner, x, y))
            .collect();
        let code = kernel(inner, None);
        let mut output = vec![23, 12];
        run(&code, &grid(&xs, &ys), &env, seed, &mut output).unwrap();
        assert_eq!(&output[2..], &values);
        let mut previous = vec![61];
        assert!(run(&code, &grid(&xs, &ys[..4]), &env, seed, &mut previous).is_none());
        assert_eq!(previous, [61]);

        for outer in [Add, Sub, Mul, Div] {
            for reverse in [false, true] {
                let code = kernel(inner, Some((outer, reverse)));
                let mut expected = seed[0];
                for n in 1..=xs.len() {
                    let next = values[n - 1];
                    let (x, y) = if reverse {
                        (next, expected)
                    } else {
                        (expected, next)
                    };
                    expected = real_word(outer, x, y);
                    assert_eq!(
                        run(
                            &code,
                            &grid(&xs[..n], &ys[..n]),
                            &env,
                            seed,
                            &mut Vec::new()
                        ),
                        Some(scalar(expected))
                    );
                }
            }
        }
    }
}

#[test]
fn dead_operations_still_guard_packed_fields() {
    use Arithmetic::*;
    let make = |extra: Op| {
        let plan = Guarded {
            code: Plan {
                ops: Box::new([
                    Op::Binary(3, Add, 0, 2),
                    Op::Binary(4, Mul, 2, 2),
                    Op::Binary(5, Sub, 1, 4),
                    Op::Integer(6, i64::MAX),
                    Op::Integer(7, 1),
                    Op::Integer(8, 0),
                    extra,
                ]),
                outputs: Box::new([3, 5]),
                tuple: true,
            },
            inputs: Box::new([]),
        };
        Kernel::lower_fields(
            &plan,
            &[Word::Unit; real::SLOTS],
            &[Kind::Real; 2],
            Kind::Real,
            None,
        )
        .unwrap()
    };
    let xs = [(-0.0f64).to_bits() as i64, 0, 1, f64::NAN.to_bits() as i64];
    let grid = Grid {
        columns: SmallVec::new(),
        rows: Axis::Range(0),
        cols: Axis::Values(Cow::Borrowed(&xs)),
        height: 1,
        width: xs.len(),
    };
    for op in [
        Op::Binary(9, Add, 6, 7),
        Op::Cast(9, 6, Base::Float),
        Op::DivideInt(9, real::IntegerDivision::Quotient, 7, 8),
    ] {
        assert!(
            fields(
                &make(op),
                &grid,
                [0; MAX_FIELDS],
                &exact::Columns::default()
            )
            .is_none()
        );
    }
    for op in [
        Op::Binary(9, Sub, 6, 7),
        Op::Cast(9, 7, Base::Float),
        Op::DivideInt(9, real::IntegerDivision::Quotient, 6, 7),
    ] {
        let (s, _) = fields(
            &make(op),
            &grid,
            [0; MAX_FIELDS],
            &exact::Columns::default(),
        )
        .unwrap();
        assert_eq!(s[..2], [f64::NAN.to_bits() as i64; 2]);
    }
    let mut code = make(Op::Bit(9, true));
    let last = code.nodes.len() - 1;
    code.nodes.push(Node {
        op: Expr::Check(last as Slot, false),
        ..code.nodes[last]
    });
    assert!(fields(&code, &grid, [0; MAX_FIELDS], &exact::Columns::default()).is_none());
}

#[test]
fn successive_updates_keep_both_roundings_and_operand_orders() {
    use Arithmetic::*;
    let xs = [
        1.0 + f64::EPSILON,
        -0.0,
        3.125,
        f64::MIN_POSITIVE,
        -1.5,
        f64::MAX,
        f64::INFINITY,
        f64::from_bits(0xfff8_0000_0000_0001),
    ]
    .map(|x| x.to_bits() as i64);
    let ys = [-1.0_f64, 0.0, -12.5, -3.25, 2.0, 0.0, -1.0, 1.0].map(|x| x.to_bits() as i64);
    let env = [0; real::SLOTS];
    let seed = scalar((1.0 - f64::EPSILON).to_bits() as i64);
    let ops = [Add, Sub, Mul, Div];
    for first in ops {
        for last in ops {
            for flip in [false, true] {
                for rev in [false, true] {
                    let (p, q) = if flip { (2, 0) } else { (0, 2) };
                    let (r, s) = if rev { (3, 4) } else { (4, 3) };
                    let code = build(
                        vec![Op::Binary(4, first, p, q), Op::Binary(5, last, r, s)],
                        true,
                    );
                    let mut expected = seed[0];
                    let apply = |op, a, b, reversed| {
                        if reversed {
                            real_word(op, b, a)
                        } else {
                            real_word(op, a, b)
                        }
                    };
                    for n in 1..=xs.len() {
                        let mid = apply(first, expected, xs[n - 1], flip);
                        expected = apply(last, mid, ys[n - 1], rev);
                        let mut output = vec![23];
                        let got = run(&code, &grid(&xs[..n], &ys[..n]), &env, seed, &mut output);
                        assert_eq!(got, Some(scalar(expected)));
                        assert_eq!(output, [23]);
                    }
                    assert!(
                        run(&code, &grid(&xs, &ys[..4]), &env, seed, &mut Vec::new()).is_none()
                    );
                }
            }
        }
    }
}

#[test]
fn facing_columns_preserve_each_direction_and_operand_order() {
    use Arithmetic::*;
    let bits = |x: f64| x.to_bits() as i64;
    let x: Vec<_> = (0..264).map(|i| bits((i as f64) - 122.0)).collect();
    let mut y: Vec<_> = (0..264).map(|i| bits(2.0 * i as f64 - 53.5)).collect();
    y[3] = bits(f64::INFINITY);
    y[7] = bits(-0.0);
    y[11] = bits(f64::from_bits(0xfff8_0000_0000_002a));
    for op in [Add, Sub, Mul, Div] {
        let code = kernel(op, None);
        for n in [17, 127, 128, 129, 259] {
            let (a, b) = (&x[2..2 + n], &y[3..3 + n]);
            for order in 0..4 {
                let result = facing(&code, &grid(a, b), order).unwrap();
                let at = |i, bit| if order & bit == 0 { i } else { n - 1 - i };
                let expected: Vec<_> = (0..n)
                    .map(|i| real_word(op, a[at(i, 1)], b[at(i, 2)]))
                    .collect();
                assert_eq!(result, expected);
            }
            assert!(facing(&code, &grid(a, &b[..n - 1]), 2).is_none());
        }
    }
}
