use super::super::{DIM, Series};
use super::*;

fn matrix(rows: &[&[i64]]) -> Matrix {
    let mut m = [[0; DIM]; DIM];
    for (dst, src) in m.iter_mut().zip(rows) {
        dst[..src.len()].copy_from_slice(src);
    }
    m[rows.len()][rows.len()] = 1;
    m
}

fn iterate(m: &Matrix, start: &[i64], n: usize) -> Vec<BigInt> {
    let mut x: Vec<_> = start.iter().copied().map(BigInt::from).collect();
    for _ in 0..n {
        x = m[..start.len()]
            .iter()
            .map(|row| {
                x.iter()
                    .zip(row)
                    .fold(BigInt::from(row[start.len()]), |sum, (v, &a)| sum + v * a)
            })
            .collect();
    }
    x
}

fn check(m: &Matrix, seed: &[i64], coeff: &[i64]) {
    let reduced = Reduction::find(m, seed).unwrap();
    assert_eq!(&reduced.c[..reduced.degree], coeff);
    for n in [1, 2, 7, 256, 257, 1023] {
        let expected = iterate(m, seed, n);
        assert_eq!(reduced.evaluate(n).unwrap(), expected);
        if n >= 256 {
            assert_eq!(Series::wide_power(m, seed, n).unwrap(), expected);
        }
    }
}

#[test]
fn one_matrix_has_different_minimal_relations_on_different_inputs() {
    let m = matrix(&[
        &[1, 0, 0, 0, -1],
        &[0, 2, 0, 0, 0],
        &[0, 0, 3, 0, 0],
        &[0, 0, 0, -2, 0],
    ]);
    check(&m, &[99, 0, 3, 0], &[3]);
    check(&m, &[99, 1, 0, 5], &[4, 0]);
    check(&m, &[99, 1, 3, 5], &[-12, 4, 3]);
}

#[test]
fn affine_offsets_moving_counters_and_negative_norms() {
    for s in [-2, -1, 1, 2] {
        for t in [-3, -1, 0, 1, 3] {
            if t + s == 1 {
                continue;
            }
            let m = matrix(&[&[0, 0, 1, 3], &[0, 1, 0, 2], &[s, 1, t, -2]]);
            let start = [7, -10, 13];
            let r = Reduction::find(&m, &start).unwrap();
            assert_eq!(r.evaluate(519).unwrap(), iterate(&m, &start, 519));
        }
    }
    let m = matrix(&[&[1, 0, -1], &[1, 2, 7]]);
    check(&m, &[299, -10], &[2]);
    let trib = matrix(&[
        &[1, 0, 0, 0, -1],
        &[0, 0, 1, 0, 0],
        &[0, 0, 0, 1, 0],
        &[0, 1, 1, 1, 0],
    ]);
    check(&trib, &[0, 0, 0, 1], &[1, 1, 1]);
}

#[test]
fn original_matrix_handles_a_unit_root_or_unrepresentable_extraction() {
    // One entry mixes a constant second difference and exponential growth.
    let unit = matrix(&[&[1, 0, 0, -1], &[1, 1, 1, 0], &[0, 0, 2, 0]]);
    let start = [300, 1, 3];
    assert!(Reduction::find(&unit, &start).is_none());
    assert_eq!(
        Series::wide_power(&unit, &start, 300).unwrap(),
        iterate(&unit, &start, 300)
    );
    let large = matrix(&[&[i64::MAX, 1]]);
    assert!(Reduction::find(&large, &[i64::MIN]).is_none());
    assert_eq!(
        Series::wide_power(&large, &[i64::MIN], 256).unwrap(),
        iterate(&large, &[i64::MIN], 256)
    );
    assert!(exact(BigInt::from(-3), -2).is_none());
    assert!(remainder::power(&[2], 1 << 20).is_none());
}

#[test]
fn small_maps_match_independent_arbitrary_precision_steps() {
    let mut accepted = 0;
    for mut bits in 0..256u32 {
        let mut m = matrix(&[
            &[1, 0, 0, 0, -1],
            &[0, 0, 0, 0, 1],
            &[0, 0, 0, 0, -3],
            &[1, 0, 1, -1, 2],
        ]);
        for row in &mut m[1..3] {
            for cell in &mut row[..4] {
                *cell = if bits & 1 == 0 { -1 } else { 1 };
                bits >>= 1;
            }
        }
        let start = [264, -1, 5, 0];
        if let Some(reduction) = Reduction::find(&m, &start) {
            let expected = iterate(&m, &start, 257);
            assert_eq!(reduction.evaluate(257).unwrap(), expected);
            accepted += 1;
        }
    }
    assert!(accepted > 100);
}

#[test]
fn common_scales_do_not_hide_the_small_relation() {
    let m = matrix(&[&[0, 1, 0], &[1, 1, 0]]);
    for scale in [1_000_000_000_000, -1_000_000_000_000] {
        check(&m, &[scale, 2 * scale], &[1, 1]);
    }
}

#[test]
fn split_geometric_coordinates_and_reject_a_late_mismatch() {
    let unit = matrix(&[&[1, 0, 0, -1], &[1, 1, 0, 0], &[0, 0, 2, 1]]);
    let start = [300, 0, 3];
    check(&unit, &start, &[-2, 3]);
    assert_eq!(
        Reduction::find(&unit, &start).unwrap().ratios,
        Some([0, 1, 2, 0])
    );
    let delayed = [[0; WIDTH], [0; WIDTH], [1; WIDTH]];
    assert_eq!(geometric(&delayed, WIDTH), None);
    let fractional = [[2; WIDTH], [3; WIDTH]];
    assert_eq!(geometric(&fractional, WIDTH), None);
    for rate in [-8, -3, -1, 0, 1, 2, 5] {
        let m = matrix(&[&[1, 0, 0, -1], &[1, rate, 0, 1], &[0, 0, -2, 0]]);
        let r = Reduction::find(&m, &start).unwrap();
        assert!(r.ratios.is_some());
        for n in [1, 2, 256, 259] {
            assert_eq!(r.evaluate(n).unwrap(), iterate(&m, &start, n));
        }
    }
}
