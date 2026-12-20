//! Binary64 operations in row-major order. SIMD lanes are independent
//! output columns. Never contract a multiply and add or reorder a sum.
use super::{Linear, List, Value};

#[inline]
pub(super) fn canonical(x: f64) -> f64 {
    if x.is_nan() { f64::NAN } else { x }
}

#[inline]
fn inner(xs: &[f64], ys: &[f64]) -> f64 {
    debug_assert_eq!(xs.len(), ys.len());
    // With only + and *, a NaN propagates until the final write.
    canonical(xs.iter().zip(ys).fold(0.0, |sum, (&x, &y)| sum + x * y))
}

pub(super) fn dot(a: &List, b: &List) -> Option<Value> {
    Some(Value::float(inner(&a.as_floats()?, &b.as_floats()?)))
}

pub(super) fn pointwise(op: Linear, a: &List, b: &List) -> Option<List> {
    let (xs, ys) = (a.as_floats()?, b.as_floats()?);
    let pairs = xs.iter().zip(ys.iter());
    Some(List::floats(match op {
        Linear::Add => pairs.map(|(&x, &y)| canonical(x + y)).collect(),
        Linear::Sub => pairs.map(|(&x, &y)| canonical(x - y)).collect(),
        Linear::Mul => unreachable!("matrix product has separate shape checks"),
    }))
}

// DenseArithmetic.row_product_exact. Each row receives terms at
// increasing inner index. Unit-stride reads replace a strided column
// walk, without a transpose or an allocation per row.
pub(super) fn product(out: &mut [f64], a: &[f64], b: &[f64], k: usize, n: usize) {
    if out.is_empty() || k == 0 {
        return;
    }
    if n == 1 {
        for (y, xs) in out.iter_mut().zip(a.chunks_exact(k)) {
            *y = inner(xs, b);
        }
        return;
    }
    for (row, xs) in out.chunks_exact_mut(n).zip(a.chunks_exact(k)) {
        for (&x, ys) in xs.iter().zip(b.chunks_exact(n)) {
            for (y, &v) in row.iter_mut().zip(ys) {
                *y += x * v;
            }
        }
        for y in row {
            *y = canonical(*y)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::{Arithmetic, Base, Scalar, binary, inner as reference};
    use super::*;

    fn cases() -> Vec<f64> {
        vec![
            0.0,
            -0.0,
            1.0,
            -1.0,
            f64::from_bits(1),
            -f64::MIN_POSITIVE,
            1.5,
            f64::MAX,
            -f64::MAX,
            f64::INFINITY,
            f64::NEG_INFINITY,
            f64::from_bits(0xfff8_0000_0000_0102),
            f64::from_bits(0x7ff0_0000_0000_0001),
        ]
    }

    #[test]
    fn addition_and_subtraction_match_each_scalar_bit_pattern() {
        let xs = cases();
        let mut a = Vec::new();
        let mut b = Vec::new();
        for &x in &xs {
            for &y in &xs {
                a.push(x);
                b.push(y);
            }
        }
        let a = List::floats(a);
        let b = List::floats(b);
        for (op, arith) in [
            (Linear::Add, Arithmetic::Add),
            (Linear::Sub, Arithmetic::Sub),
        ] {
            let out = pointwise(op, &a, &b).unwrap();
            for ((x, y), z) in a.slice().iter().zip(b.slice()).zip(out.slice()) {
                assert_eq!(*z, binary(Scalar::Real(arith), x, y).unwrap());
            }
        }
    }

    #[test]
    fn no_reassociation_or_rounding_across_a_product_and_sum() {
        let eps = f64::EPSILON;
        for (a, b) in [
            (vec![1e20, -1e20, 1.0], vec![1.0; 3]),
            (vec![-1.0, 1.0 + eps], vec![1.0, 1.0 - eps]),
            (vec![f64::MAX, f64::MAX], vec![2.0, -2.0]),
            (vec![-0.0], vec![1.0]),
            (vec![], vec![]),
        ] {
            let aa = List::floats(a.clone());
            let bb = List::floats(b.clone());
            let want = reference(Base::Float, aa.slice(), bb.slice().iter()).unwrap();
            assert_eq!(dot(&aa, &bb).unwrap(), want);
            for n in [1, 3, 8, 17] {
                let mut output = vec![0.0; n];
                let rhs: Vec<_> = b.iter().flat_map(|&x| std::iter::repeat_n(x, n)).collect();
                product(&mut output, &a, &rhs, a.len(), n);
                for x in output {
                    assert_eq!(Value::float(x), want);
                }
            }
        }
    }

    #[test]
    fn matrix_entries_match_ordered_scalar_kernel_including_short_rows() {
        let special = cases();
        for (m, k, n) in [
            (0, 0, 0),
            (3, 0, 1),
            (3, 0, 0),
            (3, 2, 0),
            (1, 1, 1),
            (4, 5, 1),
            (5, 7, 3),
            (5, 4, 17),
            (2, 13, 13),
        ] {
            let a: Vec<f64> = (0..m * k).map(|i| (i as f64 - 3.0) / 7.0).collect();
            let b: Vec<f64> = (0..k * n)
                .map(|i| {
                    if k == 13 {
                        special[i % special.len()]
                    } else {
                        (i as f64 - 2.0) / 3.0
                    }
                })
                .collect();
            let mut out = vec![0.0; m * n];
            product(&mut out, &a, &b, k, n);
            let av: Vec<_> = a.into_iter().map(Value::float).collect();
            let bv: Vec<_> = b.into_iter().map(Value::float).collect();
            for i in 0..m {
                for j in 0..n {
                    let expected = reference(
                        Base::Float,
                        &av[i * k..(i + 1) * k],
                        bv.iter().skip(j).step_by(n),
                    )
                    .unwrap();
                    assert_eq!(
                        Value::float(out[i * n + j]),
                        expected,
                        "{m}x{k} * {k}x{n} at ({i},{j})"
                    );
                }
            }
        }
    }
}
