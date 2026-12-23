use super::*;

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
                    let result = binary(&a, &b, &mut out[..len], kind, op);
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
