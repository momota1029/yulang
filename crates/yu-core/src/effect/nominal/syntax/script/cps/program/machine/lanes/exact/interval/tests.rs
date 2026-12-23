use super::*;
use Arithmetic::*;

fn span(lo: f64, hi: f64) -> Range {
    Range {
        span: Span(lo, hi),
        grid: None,
    }
}

#[test]
fn bounds_include_rounded_values_on_both_sides_of_zero() {
    for (a, b) in [
        ([-3.0, -0.0, 1.3, 14.0], [0.2, 0.8, 3.5]),
        ([-2.0, 0.1, 0.7, 1.0], [-7.5, -0.5, -0.3]),
        (
            [0.0, f64::from_bits(1), f64::MIN_POSITIVE, 1.0],
            [2.0, 5.0, 11.0],
        ),
    ] {
        for op in [Add, Sub, Mul, Div] {
            let Span(low, high) = span(a[0], a[3])
                .binary(op, span(b[0], b[2]), false)
                .unwrap()
                .number()
                .unwrap();
            for x in a {
                for y in b {
                    let v = match op {
                        Add => x + y,
                        Sub => x - y,
                        Mul => x * y,
                        Div => x / y,
                        _ => unreachable!(),
                    };
                    assert!(low <= v && v <= high);
                }
            }
        }
    }
}

#[test]
fn matching_intervals_do_not_establish_equality() {
    let x = span(-1.0, 2.0);
    let Span(lo, hi) = x.binary(Sub, x, false).unwrap().number().unwrap();
    assert_eq!((lo, hi), (-3.0, 3.0));
    assert_eq!(x.binary(Eq, x, false).unwrap().truth(), Some(None));
    assert_eq!(x.binary(Eq, x, true).unwrap().truth(), Some(Some(true)));
    let Span(lo, hi) = x.binary(Sub, x, true).unwrap().number().unwrap();
    assert_eq!((lo, hi), (0.0, 0.0));
}

#[test]
fn integer_intervals_keep_interior_remainders_and_exact_endpoints() {
    use real::IntegerDivision::{Quotient, Remainder};
    for (x, y) in [(-20, 20), (0, 20), (-34, -8), (15, 64)] {
        let a = Span(x as f64, y as f64);
        for (lo, hi) in [(-11, -5), (1, 16), (7, 7)] {
            let b = Span(lo as f64, hi as f64);
            for op in [Quotient, Remainder] {
                let span = a.division(op, b).unwrap();
                for n in x..=y {
                    for d in lo..=hi {
                        let v = op.checked(n, d).unwrap() as f64;
                        assert!(span.0 <= v && v <= span.1);
                    }
                }
            }
        }
    }
    let a = Span(0.0, (1i64 << 53) as f64);
    assert!(a.integers(Add, Span(1.0, 1.0)).is_none());
    assert!(a.integers(Mul, a).is_none());
    assert!(a.division(Remainder, Span(-2.0, 1.0)).is_none());
}

#[test]
fn nonfinite_or_unbounded_inputs_decline_the_check() {
    let x = span(-1.0, 2.0);
    for d in [x, span(-1.0, -0.0), span(0.0, 1.0), span(-0.0, 0.0)] {
        assert!(x.binary(Div, d, false).is_none());
    }
    assert!(x.binary(Mul, span(0.0, f64::MAX), false).is_none());
    for v in [f64::NAN, f64::NEG_INFINITY, f64::INFINITY] {
        assert!(Span::real(v.to_bits() as i64).is_none());
    }
    assert!(integer((1 << 53) + 1).is_none());
}

#[test]
fn an_unknown_or_rounded_unit_keeps_only_the_finite_enclosure() {
    let x = |v: f64| Range::real(v.to_bits() as i64).unwrap();
    let column = Range::integers(Span(-253.0, 129.0));
    let quarter = x(-0.25)
        .binary(Mul, column, false)
        .unwrap()
        .range()
        .unwrap();
    let merged = quarter.join(x(0.03125));
    let grid = merged.grid.unwrap();
    assert_eq!(grid.magnitude(), Some(63.25));
    assert!(grid.repeated(1 << 20).is_some());
    for rounded in [
        x(1.0).binary(Div, x(3.0), false).unwrap(),
        quarter.binary(Add, x(0.1), false).unwrap(),
        x(f64::from_bits(1)).binary(Mul, x(0.5), false).unwrap(),
        x(1.0).binary(Add, x((1u64 << 53) as f64), false).unwrap(),
    ] {
        let r = rounded.range().unwrap();
        assert!(r.grid.is_none());
        assert!(r.join(merged).grid.is_none());
    }
    assert!(quarter.join(x(0.1)).grid.is_none());
    assert!(
        quarter
            .join(x(-0.0))
            .grid
            .unwrap()
            .repeated(1 << 20)
            .is_some()
    );
}
