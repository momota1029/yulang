//! RoundedScans.lanes. Split each addition into a step on one fixed
//! grid and a remainder on a finer grid. If any prefix might change
//! the spacing, replay the original recurrence from the block seed.
use super::{Sum, real};

const ROWS: usize = 128;
const WIDTH: usize = 4;
type Block = [i64; ROWS];

pub(super) fn run(
    initial: Sum,
    left: &[i64],
    right: &[i64],
    term: impl Fn(f64, f64) -> f64 + Copy,
) -> (Sum, usize) {
    debug_assert_eq!(left.len(), right.len());
    #[cfg(target_arch = "x86_64")]
    if left.len() >= ROWS && std::is_x86_feature_detected!("avx2") {
        // SAFETY: the feature is available for the duration of this call.
        return unsafe { wide(initial, left, right, term) };
    }
    blocks(initial, left, right, term)
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
fn wide(
    initial: Sum,
    left: &[i64],
    right: &[i64],
    term: impl Fn(f64, f64) -> f64 + Copy,
) -> (Sum, usize) {
    blocks(initial, left, right, term)
}

#[inline(always)]
fn blocks(
    mut sum: Sum,
    left: &[i64],
    right: &[i64],
    term: impl Fn(f64, f64) -> f64 + Copy,
) -> (Sum, usize) {
    let (a, tail_a) = left.as_chunks::<ROWS>();
    let (b, tail_b) = right.as_chunks::<ROWS>();
    let mut accepted = 0;
    let mut skip = 0;
    let mut misses = 0;
    for (xs, ys) in a.iter().zip(b) {
        if skip != 0 {
            skip -= 1;
        } else if let Some(next) = attempt(sum, xs, ys, term) {
            sum = next;
            accepted += ROWS;
            misses = 0;
            continue;
        } else {
            // Avoid paying for two full passes over repeatedly
            // cancelling data. Recheck after a bounded interval.
            misses = (misses + 1).min(6);
            skip = (1 << (misses / 2)) - 1;
        }
        for (&x, &y) in xs.iter().zip(ys) {
            sum.step(term(real(x), real(y)));
        }
    }
    for (&x, &y) in tail_a.iter().zip(tail_b) {
        sum.step(term(real(x), real(y)));
    }
    (sum, accepted)
}

// B is the lower edge of the current magnitude interval. Its spacing
// U = B * 2^-52 is constant strictly between B and 2B. Work far enough
// from the subnormal range that the finer spacing U * 2^-36 is normal.
#[inline(always)]
fn attempt(
    Sum(s, c): Sum,
    left: &Block,
    right: &Block,
    term: impl Fn(f64, f64) -> f64,
) -> Option<Sum> {
    const { assert!(ROWS <= 256 && ROWS.is_multiple_of(WIDTH)) };
    let bits = s.to_bits() & 0x7ff0_0000_0000_0000;
    if !(89..2046).contains(&(bits >> 52)) {
        return None;
    }
    let scale = |shift: u64| f64::from_bits(bits - (shift << 52));
    let min = scale(36);
    let anchor = min * 1.5;
    if !(c.abs() < min * 0.25 && (anchor + c) - anchor == c) {
        return None;
    }
    let center = scale(0) * 1.5;
    let margin = scale(1) - (s.abs() - center).abs();
    if margin == 0.0 {
        return None;
    }
    let half = scale(53);
    let mut high = [0.0; WIDTH];
    let mut low = [0.0; WIDTH];
    let mut distance = [0.0; WIDTH];
    let mut invalid = [0u64; WIDTH];
    let chunks = left
        .as_chunks::<WIDTH>()
        .0
        .iter()
        .zip(right.as_chunks::<WIDTH>().0);
    for (xs, ys) in chunks {
        for i in 0..WIDTH {
            let x = term(real(xs[i]), real(ys[i]));
            let delta = (center + x) - center;
            let error = x - delta;
            // Strict: at a midpoint the old sum's parity matters.
            // Inputs and c are multiples of the finer unit. Even the
            // sum of all |error| plus |c| stays strictly below min.
            let usable = ((x.abs() >= min) | (x == 0.0)) & (error.abs() < half);
            invalid[i] |= u64::from(!usable);
            high[i] += delta;
            low[i] += error;
            distance[i] += delta.abs();
        }
    }
    // Nonnegative sums cannot shrink across the margin. Below it all
    // deltas and partial sums are exact multiples of U. Thus |s| > |x|
    // throughout and the original error is precisely (s - next) + x.
    if distance.into_iter().sum::<f64>() < margin && invalid == [0; WIDTH] {
        Some(Sum(
            s + high.into_iter().sum::<f64>(),
            c + low.into_iter().sum::<f64>(),
        ))
    } else {
        None
    }
}

#[cfg(test)]
mod tests;
