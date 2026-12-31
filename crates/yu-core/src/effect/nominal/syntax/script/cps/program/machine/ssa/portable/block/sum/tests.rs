use super::super::{
    Arithmetic::*,
    Op,
    tests::{bind, plan},
};
use super::*;
use IntegerDivision::*;

fn check_moments(n: u64, a: u64, b: u64, m: u64) {
    let mut expected = [Wrapping(0); 6];
    for j in 0..n {
        let q = (u128::from(a) * u128::from(j) + u128::from(b)) / u128::from(m);
        let (i, q) = (Wrapping(j as i64), Wrapping(q as i64));
        for (dst, term) in expected
            .iter_mut()
            .zip([Wrapping(1), i, q, i * i, i * q, q * q])
        {
            *dst += term;
        }
    }
    let line = Some((a, b, m));
    for coeffs in [
        [1, -2, 3, 0, 0, 0],
        [1, 2, 0, -3, 0, 0],
        [-1, 0, 1, 2, 0, 0],
        [1, -2, 3, 4, 5, 6],
    ] {
        let terms = coeffs.map(Wrapping);
        let want = terms.into_iter().zip(expected).map(|(x, y)| x * y).sum();
        assert_eq!(
            moments::total(n, line, terms),
            Some(want),
            "{n} {a} {b} {m} {coeffs:?}"
        );
    }
    assert_eq!(moments::sums(n, line), Some(expected), "{n} {a} {b} {m}");
}

#[test]
fn exchanged_axes_and_large_wrapped_sums_match_individual_quotients() {
    for n in 1..=12 {
        for a in 0..=13 {
            for b in 0..=11 {
                for m in 1..=13 {
                    check_moments(n, a, b, m);
                }
            }
        }
    }
    let high = 1 << 63;
    for (a, b, m) in [
        (high, 0, 1),
        (0, high, 1),
        (1, high - 1, high),
        (high - 1, 1, high),
    ] {
        check_moments(2, a, b, m);
    }
    check_moments(4096, 233, 0, 1021);
    check_moments(4096, (high - 1) / 4096, 19, 13);
    check_moments(65536, 832040, 121393, 1346269);
}

fn line(first: i64, step: i64) -> Progression {
    Progression {
        first,
        step,
        division: None,
    }
}

#[test]
fn signed_columns_and_rebound_constants_match_checked_steps() {
    let mut p = plan(&[
        Op::State(0),
        Op::Input(0),
        Op::Binary(Mul, 5, 8),
        Op::Binary(Add, 9, 6),
        Op::Binary(Mul, 10, 10),
        Op::Binary(Sub, 7, 11),
    ]);
    p.outputs.push(12);
    let (block, prepared) = bind(&p).unwrap();
    let mut values = prepared.initial.to_vec();
    for (first, step) in [
        (-9000, 11),
        (-77, -43),
        (0, -7),
        (1905, -15),
        (1, 17),
        (17, 0),
    ] {
        for op in [Quotient, Remainder] {
            for d in [1, -9, 23, i64::MIN] {
                for (seed, scale) in [(19, 3), (-51, -7)] {
                    values[8] = scale;
                    let f = Progression {
                        first,
                        step,
                        division: Some((op, d)),
                    };
                    let g = line(-83, 2);
                    for fields in [[f, g], [g, f]] {
                        let rows = (0..128)
                            .map(|i| {
                                fields.map(|v| {
                                    let x = v.first + v.step * i;
                                    v.division.map_or(x, |(op, d)| op.checked(x, d).unwrap())
                                })
                            })
                            .collect::<Vec<_>>();
                        let mut expected = [seed];
                        block.run(&rows, &values, &mut expected, &mut []).unwrap();
                        assert_eq!(block.sum(fields, 128, &values, seed), Some(expected[0]));
                    }
                }
            }
        }
    }
}

#[test]
fn only_proven_translations_skip_the_loop() {
    let mut p = plan(&[Op::State(0), Op::Binary(Add, 7, 5), Op::Binary(Sub, 8, 6)]);
    p.outputs.push(9);
    let fields = [line(1, 0); 2];
    let sum = |p: &super::super::Plan, fields, seed| {
        let (b, args) = bind(p).unwrap();
        b.sum(fields, 128, &args.initial, seed)
    };
    // A zero net change can overflow before the subtraction.
    assert_eq!(sum(&p, fields, 42), Some(42));
    assert_eq!(sum(&p, fields, i64::MAX), None);
    p.nodes[8].op = Op::Binary(Mul, 5, 5);
    p.nodes[9].op = Op::Binary(Add, 7, 6);
    // The product is discarded, but its overflow check still matters.
    assert_eq!(sum(&p, [line(1 << 40, 0), fields[1]], 0), None);
    assert_eq!(sum(&p, fields, i64::MAX - 127), None);
    p.nodes[9].op = Op::Binary(Sub, 8, 7);
    assert_eq!(sum(&p, fields, 1), None);
    p.nodes[9].op = Op::Binary(Add, 7, 6);
    let divided = Progression {
        first: 91,
        step: -1,
        division: Some((Remainder, 7)),
    };
    assert_eq!(sum(&p, [divided, fields[1]], 0), None);
    let positive = Progression { step: 1, ..divided };
    assert_eq!(sum(&p, [positive; 2], 0), None);
}

#[test]
fn large_numerators_can_have_small_signed_remainders() {
    let mut p = plan(&[Op::State(0), Op::Binary(Mul, 5, 6), Op::Binary(Add, 7, 8)]);
    p.outputs.push(9);
    let (block, args) = bind(&p).unwrap();
    let f = Progression {
        first: i64::MIN,
        step: 1,
        division: Some((Remainder, -23)),
    };
    let expected = (0..131).map(|i| ((i64::MIN + i) % -23) * (i - 65)).sum();
    assert_eq!(
        block.sum([f, line(-65, 1)], 131, &args.initial, 0),
        Some(expected)
    );
}
