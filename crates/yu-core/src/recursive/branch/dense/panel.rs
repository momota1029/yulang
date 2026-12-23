//! Independent Givens rotations over a private block of input rows.
//! On diagonal t, pivot start+i sees input row t-i. For each fixed
//! pivot that row increases, and for each fixed row the pivot increases.
//! This is the pair of visit orders required by BlockQR.schedule_eq.
use super::{insert, mix, rotation, rotations, scale};

const LANES: usize = 4;
type Axis = [f64; LANES];

pub(super) fn update(factor: &mut [f64], w: usize, data: &mut [f64]) {
    let (p, m) = (factor.len() / w, data.len() / w);
    let mut start = 0;
    while m >= LANES && start + LANES <= p {
        for t in 0..LANES - 1 {
            edge(factor, data, w, start, t, 0..t + 1);
        }
        for t in LANES - 1..m {
            let x = std::array::from_fn(|i| factor[(start + i) * (w + 1)]);
            let y = std::array::from_fn(|i| data[(t - i) * w + start + i]);
            let turns = coefficients(x, y);
            for (i, turn) in turns.into_iter().enumerate() {
                let j = start + i;
                mix(
                    j,
                    &mut factor[j * w..][..w],
                    &mut data[(t - i) * w..][..w],
                    turn,
                );
            }
        }
        for t in m..m + LANES - 1 {
            edge(factor, data, w, start, t, t + 1 - m..LANES);
        }
        start += LANES;
    }
    if start < p {
        for row in data.chunks_exact_mut(w) {
            insert(factor, row, start);
        }
    }
}

fn edge(
    factor: &mut [f64],
    data: &mut [f64],
    w: usize,
    start: usize,
    t: usize,
    lanes: std::ops::Range<usize>,
) {
    for i in lanes {
        let j = start + i;
        let pivot = &mut factor[j * w..][..w];
        let row = &mut data[(t - i) * w..][..w];
        mix(j, pivot, row, axis_rotation(pivot[j], row[j]));
    }
}

#[inline]
pub(super) fn coefficients(x: Axis, y: Axis) -> [(f64, f64); LANES] {
    if (0..LANES).any(|i| x[i] == 0.0 || y[i] == 0.0) {
        return std::array::from_fn(|i| axis_rotation(x[i], y[i]));
    }
    rotations(x, y, std::array::from_fn(|i| scale(x[i], y[i])))
}

// With exactly one finite nonzero coordinate, t = 1 and the six
// steps from 1.5 round to exactly 1. The zero retains its sign.
// Still mix every live column, including any exceptional values.
#[inline]
fn axis_rotation(x: f64, y: f64) -> (f64, f64) {
    if y == 0.0 && x.is_finite() {
        return if x == 0.0 {
            (1.0, 0.0)
        } else {
            (1.0f64.copysign(x), y)
        };
    }
    if x == 0.0 && y.is_finite() {
        return (x, 1.0f64.copysign(y));
    }
    rotation(x, y)
}
