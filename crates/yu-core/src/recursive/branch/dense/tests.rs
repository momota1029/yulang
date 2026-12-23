//! Independent, row-by-row reading of §4b.3.
use super::*;
use std::borrow::Cow;

fn reference(x: f64, y: f64) -> (f64, f64) {
    let magnitude = |a: f64| if a < 0.0 { 0.0 - a } else { a };
    let (ax, ay) = (magnitude(x), magnitude(y));
    let m = if ax > ay { ax } else { ay };
    if m == 0.0 {
        return (1.0, 0.0);
    }
    let (a, b) = (x / m, y / m);
    let t = a * a + b * b;
    let mut h = 1.5;
    for _ in 0..6 {
        h = (h + t / h) * 0.5;
    }
    let r = m * h;
    if r == 0.0 { (1.0, 0.0) } else { (x / r, y / r) }
}

fn compare(p: usize, w: usize, n: usize, value: impl Fn(usize) -> f64) {
    let input = (0..n * w).map(&value).collect::<Vec<_>>();
    let initial = (n * w..(n + p) * w).map(value).collect::<Vec<_>>();
    let mut expected = initial.clone();
    for (i, pivot) in expected.chunks_exact_mut(w).enumerate() {
        pivot[..i].fill(0.0);
    }
    for row in input.clone().chunks_exact_mut(w) {
        for (i, pivot) in expected.chunks_exact_mut(w).enumerate() {
            let (c, s) = reference(pivot[i], row[i]);
            for j in i..w {
                let (a, b) = (pivot[j], row[j]);
                pivot[j] = canonical(c * a + s * b);
                row[j] = canonical(c * b - s * a);
            }
        }
    }
    let bits = |xs: Vec<f64>| xs.into_iter().map(f64::to_bits).collect::<Vec<_>>();
    let expected = bits(expected);
    for data in [Cow::Borrowed(input.as_slice()), Cow::Owned(input.clone())] {
        let mut factor = initial.clone();
        update(&mut factor, w, data);
        assert_eq!(bits(factor), expected, "{p} pivots, width {w}, {n} rows");
    }
}

#[test]
fn incomplete_diagonals_multiple_panels_and_response_columns() {
    let value = |i: usize| ((i * 617 + 31) % 1999) as f64 / 97.0 - 10.0;
    for p in 1..=12 {
        for w in [p, p + 3] {
            for n in [0, 1, 2, 3, 4, 5, 7, 8, 9, 31] {
                compare(p, w, n, value);
            }
        }
    }
    compare(5, 7, 4789, value);
}

#[test]
fn exceptional_lanes_and_signed_axis_rotations() {
    let xs = [
        0.0,
        -0.0,
        1.0,
        -1.0,
        f64::from_bits(1),
        -f64::from_bits(1),
        f64::MIN_POSITIVE,
        -f64::MAX,
        f64::MAX,
        f64::INFINITY,
        f64::NEG_INFINITY,
        f64::from_bits(0xfff8_1234_5678_9abc),
        f64::from_bits(0x7ff0_0000_0000_0012),
    ];
    for x in xs {
        for y in xs {
            let bits = |(a, b): (f64, f64)| (canonical(a).to_bits(), canonical(b).to_bits());
            let target = bits(reference(x, y));
            assert_eq!(bits(rotation(x, y)), target);
            for lane in 0..4 {
                let mut left = [3.0; 4];
                let mut right = [4.0; 4];
                left[lane] = x;
                right[lane] = y;
                assert_eq!(bits(panel::coefficients(left, right)[lane]), target);
            }
        }
    }
    // Empty updates retain the original NaN bits above the diagonal.
    // One row is already enough to rewrite every live entry.
    for n in [0, 1] {
        compare(5, 7, n, |i| xs[i % xs.len()]);
    }
    for stride in 0..xs.len() {
        compare(9, 11, 13, |i| xs[(i * stride + i / 11) % xs.len()]);
    }
}
