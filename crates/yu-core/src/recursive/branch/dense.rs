//! §4b.2–3. Pure arithmetic on validated rectangular columns.
//! The execution engines own shape checks, storage and control flow.
use super::{Arithmetic, Base, Op as Scalar, Value};
use crate::fatal::Exit;
mod panel;
#[cfg(test)]
mod tests;

#[derive(Clone, Copy)]
pub(crate) enum Linear {
    Add,
    Sub,
    Mul,
}

pub(crate) fn operator(base: Base, op: Arithmetic) -> Option<Scalar> {
    Some(match base {
        Base::Int => match op {
            Arithmetic::Add => Scalar::Add,
            Arithmetic::Sub => Scalar::Sub,
            Arithmetic::Mul => Scalar::Mul,
            _ => return None,
        },
        Base::Rat => Scalar::Rational(op),
        Base::Float => Scalar::Real(op),
        _ => return None,
    })
}

pub(crate) fn binary(op: Scalar, x: &Value, y: &Value) -> Option<Value> {
    let Exit::Return(v) = op.borrowed(x, y)? else {
        return None;
    };
    Some(v)
}

pub(crate) fn inner<'a>(
    base: Base,
    row: &[Value],
    other: impl Iterator<Item = &'a Value>,
) -> Option<Value> {
    let mut sum = Value::Num(0.into()).convert(base)?;
    let add = operator(base, Arithmetic::Add)?;
    let mul = operator(base, Arithmetic::Mul)?;
    for (x, y) in row.iter().zip(other) {
        sum = binary(add, &sum, &binary(mul, x, y)?)?;
    }
    Some(sum)
}

// Binary64 operations in row-major order. Keep sums in source order.
#[inline]
pub(crate) fn canonical(x: f64) -> f64 {
    if x.is_nan() { f64::NAN } else { x }
}

#[inline]
pub(crate) fn dot(xs: &[f64], ys: &[f64]) -> f64 {
    debug_assert_eq!(xs.len(), ys.len());
    dot_from(xs, ys.iter().copied())
}

// Packed lists can supply the same binary64 operands without allocating
// and unpacking a dense vector for every row.
#[inline]
pub(crate) fn dot_from(xs: &[f64], ys: impl Iterator<Item = f64>) -> f64 {
    // With only + and *, a NaN propagates until the final write.
    canonical(xs.iter().zip(ys).fold(0.0, |sum, (&x, y)| sum + x * y))
}

pub(crate) fn pointwise(op: Linear, xs: &[f64], ys: &[f64]) -> Vec<f64> {
    let pairs = xs.iter().zip(ys.iter());
    match op {
        Linear::Add => pairs.map(|(&x, &y)| canonical(x + y)).collect(),
        Linear::Sub => pairs.map(|(&x, &y)| canonical(x - y)).collect(),
        Linear::Mul => unreachable!("matrix product has separate shape checks"),
    }
}

// DenseArithmetic.row_product_exact. Each row receives terms at
// increasing inner index. Unit-stride reads replace a strided column
// walk, without a transpose or an allocation per row.
pub(crate) fn product(out: &mut [f64], a: &[f64], b: &[f64], k: usize, n: usize) {
    if out.is_empty() || k == 0 {
        return;
    }
    if n == 1 {
        for (y, xs) in out.iter_mut().zip(a.chunks_exact(k)) {
            *y = dot(xs, b);
        }
        return;
    }
    // Four independent rows share one scan of the right operand.
    // Each output still rounds every multiply and add in increasing k.
    #[cfg(target_arch = "x86_64")]
    let start = if n >= 8 && k >= 8 && out.len() / n >= 4 && std::is_x86_feature_detected!("avx") {
        // SAFETY: the CPU supports all instructions emitted in tiles.
        unsafe { tiles::<false>(out, a, b, k, n) }
    } else {
        0
    };
    #[cfg(not(target_arch = "x86_64"))]
    let start = 0;
    let mut rows = out.chunks_exact_mut(n);
    let mut left = a.chunks_exact(k);
    while rows.len() >= 4 {
        let [r0, r1, r2, r3] = std::array::from_fn(|_| rows.next().unwrap());
        let [a0, a1, a2, a3] = std::array::from_fn(|_| left.next().unwrap());
        if start < n {
            for (i, ys) in b.chunks_exact(n).enumerate() {
                let (x0, x1, x2, x3) = (a0[i], a1[i], a2[i], a3[i]);
                for j in start..n {
                    let v = ys[j];
                    r0[j] += x0 * v;
                    r1[j] += x1 * v;
                    r2[j] += x2 * v;
                    r3[j] += x3 * v;
                }
            }
        }
        for row in [r0, r1, r2, r3] {
            for y in row {
                *y = canonical(*y);
            }
        }
    }
    for (row, xs) in rows.zip(left) {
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

// Fill the lower triangle of a zeroed n by n matrix with row dots.
// The caller checks finiteness before mirroring it. A false return
// leaves the output untouched for the ordinary rectangular product.
pub(crate) fn lower_gram(out: &mut [f64], a: &[f64], k: usize, n: usize) -> bool {
    #[cfg(not(target_arch = "x86_64"))]
    let _ = (out, a, k, n);
    #[cfg(target_arch = "x86_64")]
    if n >= 8 && std::is_x86_feature_detected!("avx") {
        let full = n / 8 * 8;
        // SAFETY: the CPU supports the AVX tile kernel. Its only
        // allocation precedes the first write.
        if unsafe { tiles::<true>(&mut out[..full * n], a, a, k, n) } == 0 {
            return false;
        }
        for i in full..n {
            let row = &a[i * k..(i + 1) * k];
            for (dst, other) in out[i * n..=i * n + i].iter_mut().zip(a.chunks_exact(k)) {
                *dst = dot(row, other);
            }
        }
        return true;
    }
    false
}

// Four rows by eight columns give eight independent four-double AVX
// accumulators. Pack a narrow panel once for all row groups to avoid
// a full row stride between successive loads. Each cell still receives
// all k terms in order, with a rounding after each multiply and add.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx")]
fn tiles<const GRAM: bool>(out: &mut [f64], a: &[f64], b: &[f64], k: usize, n: usize) -> usize {
    const PANEL: usize = 256;
    let end = n / 8 * 8;
    let mut panel = Vec::<[f64; 8]>::new();
    if panel.try_reserve_exact(k.min(PANEL)).is_err() {
        return 0;
    }
    for first in (0..k).step_by(PANEL) {
        let last = (first + PANEL).min(k);
        let block = &b[first * n..last * n];
        for j in (0..end).step_by(8) {
            panel.clear();
            let skip = if GRAM {
                // Pack eight original rows as columns. Skip whole
                // output tiles above the diagonal.
                let group = &b[j * k..(j + 8) * k];
                panel.extend((first..last).map(|i| std::array::from_fn(|r| group[r * k + i])));
                j
            } else {
                panel.extend(
                    block
                        .chunks_exact(n)
                        .map(|ys| *ys[j..].first_chunk::<8>().unwrap()),
                );
                0
            };
            let mut rows = out[skip * n..].chunks_exact_mut(n);
            let mut left = a[skip * k..].chunks_exact(k);
            while rows.len() >= 4 {
                let y: [&mut [f64; 8]; 4] =
                    std::array::from_fn(|_| rows.next().unwrap()[j..].first_chunk_mut().unwrap());
                let x: [&[f64]; 4] = std::array::from_fn(|_| &left.next().unwrap()[first..last]);
                let mut sums: [[f64; 8]; 4] = std::array::from_fn(|r| *y[r]);
                for (i, right) in panel.iter().enumerate() {
                    for r in 0..4 {
                        let v = x[r][i];
                        for c in 0..8 {
                            sums[r][c] += v * right[c];
                        }
                    }
                }
                for r in 0..4 {
                    *y[r] = sums[r];
                }
            }
        }
    }
    end
}

// §4b.3. The caller checks p > 0, w >= p and the rectangular shapes.
// The state is private. Reuse a private input block, copying shared rows.
pub(crate) fn update(factor: &mut [f64], w: usize, input: std::borrow::Cow<'_, [f64]>) {
    for (i, row) in factor.chunks_exact_mut(w).enumerate() {
        row[..i].fill(0.0);
    }
    // An empty update still zeroes the lower triangle above. The
    // other entries, including any input NaN bits, are untouched.
    if input.is_empty() {
        return;
    }
    // Flattening a batch of concatenated rows already produced private
    // scratch space. An existing packed slice may still have live aliases.
    match input {
        std::borrow::Cow::Owned(mut values) => {
            // Keep the private rows close when several panels traverse
            // them. Bound the working set without another allocation.
            let words = (32768 / w).max(1) * w;
            for block in values.chunks_mut(words) {
                panel::update(factor, w, block);
            }
        }
        std::borrow::Cow::Borrowed(values) => {
            let mut scratch = vec![0.0; w];
            for row in values.chunks_exact(w) {
                scratch.copy_from_slice(row);
                insert(factor, &mut scratch, 0);
            }
        }
    }
    // On a nonempty block every live entry has gone through mix.
    // Intermediate comparisons and rotations cannot read NaN bits.
    // Signed zeros stay significant throughout. See deferred_normalization.
    for x in factor {
        *x = canonical(*x);
    }
}

fn insert(factor: &mut [f64], row: &mut [f64], start: usize) {
    for (i, pivot) in factor.chunks_exact_mut(row.len()).enumerate().skip(start) {
        mix(i, pivot, row, rotation(pivot[i], row[i]));
    }
}

#[inline]
fn mix(i: usize, pivot: &mut [f64], row: &mut [f64], (c, s): (f64, f64)) {
    // BlockQR.update_eq. Only the pivot's top result remains live.
    pivot[i] = c * pivot[i] + s * row[i];
    for (x, y) in pivot[i + 1..].iter_mut().zip(&mut row[i + 1..]) {
        let (a, b) = (*x, *y);
        *x = c * a + s * b;
        *y = c * b - s * a;
    }
}

#[inline]
fn scale(x: f64, y: f64) -> f64 {
    // In particular, max and hypot differ on NaNs.
    let magnitude = |a: f64| if a < 0.0 { 0.0 - a } else { a };
    let (ax, ay) = (magnitude(x), magnitude(y));
    if ax > ay { ax } else { ay }
}

// Six ordered Newton steps per lane. All scales must be nonzero.
#[inline]
fn rotations<const N: usize>(x: [f64; N], y: [f64; N], m: [f64; N]) -> [(f64, f64); N] {
    let mut t = [0.0; N];
    let mut h = [1.5; N];
    for i in 0..N {
        let (a, b) = (x[i] / m[i], y[i] / m[i]);
        t[i] = a * a + b * b;
    }
    for _ in 0..6 {
        for i in 0..N {
            h[i] = (h[i] + t[i] / h[i]) * 0.5;
        }
    }
    std::array::from_fn(|i| {
        let r = m[i] * h[i];
        if r == 0.0 {
            (1.0, 0.0)
        } else {
            (x[i] / r, y[i] / r)
        }
    })
}

pub(crate) fn rotation(x: f64, y: f64) -> (f64, f64) {
    let m = scale(x, y);
    if m == 0.0 {
        (1.0, 0.0)
    } else {
        rotations([x], [y], [m])[0]
    }
}
