//! RoundedScans.lanes. Split each addition into a step on one fixed
//! grid and a remainder on a finer grid. If any prefix might change
//! the spacing, replay the original recurrence from the block seed.
use super::{Sum, real};

pub(super) const ROWS: usize = 128;
const WIDTH: usize = 4;
type Block = [i64; ROWS];

pub(super) fn run<const COMPENSATE: bool>(
    initial: Sum,
    left: &[i64],
    right: &[i64],
    floor: Option<f64>,
    term: impl Fn(f64, f64) -> f64 + Copy,
) -> (Sum, usize) {
    debug_assert_eq!(left.len(), right.len());
    #[cfg(target_arch = "x86_64")]
    if left.len() >= ROWS && std::is_x86_feature_detected!("avx2") {
        // SAFETY: the feature is available for the duration of this call.
        return unsafe { wide::<COMPENSATE>(initial, left, right, floor, term) };
    }
    blocks::<COMPENSATE>(initial, left, right, floor, term)
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
fn wide<const COMPENSATE: bool>(
    initial: Sum,
    left: &[i64],
    right: &[i64],
    floor: Option<f64>,
    term: impl Fn(f64, f64) -> f64 + Copy,
) -> (Sum, usize) {
    blocks::<COMPENSATE>(initial, left, right, floor, term)
}

#[inline(always)]
fn blocks<const COMPENSATE: bool>(
    mut sum: Sum,
    left: &[i64],
    right: &[i64],
    floor: Option<f64>,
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
        } else if sum.0.to_bits() == 0 && all_zero(xs, ys, term) {
            // From +0 either signed zero leaves +0 and contributes
            // +0. One such addition suffices, even if c started at -0.
            if COMPENSATE {
                sum.1 += 0.0;
            }
            misses = 0;
            continue;
        } else if let Some(next) = attempt::<COMPENSATE>(sum, xs, ys, floor, term) {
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
            sum.step::<COMPENSATE>(term(real(x), real(y)));
        }
    }
    for (&x, &y) in tail_a.iter().zip(tail_b) {
        sum.step::<COMPENSATE>(term(real(x), real(y)));
    }
    (sum, accepted)
}

#[inline(always)]
fn all_zero(xs: &Block, ys: &Block, term: impl Fn(f64, f64) -> f64) -> bool {
    let bits = xs.iter().zip(ys).fold(0u64, |bits, (&x, &y)| {
        bits | term(real(x), real(y)).to_bits()
    });
    bits << 1 == 0 // ignore only the sign bit
}

// B is the lower edge of the current magnitude interval. Its spacing
// U = B * 2^-52 is constant strictly between B and 2B. Work far enough
// from the subnormal range to use a normal finer spacing.
#[inline(always)]
fn attempt<const COMPENSATE: bool>(
    Sum(s, c): Sum,
    left: &Block,
    right: &Block,
    floor: Option<f64>,
    term: impl Fn(f64, f64) -> f64,
) -> Option<Sum> {
    const { assert!(ROWS <= 256 && ROWS.is_multiple_of(WIDTH)) };
    const EXPONENT: u64 = 0x7ff0_0000_0000_0000;
    let bits = s.to_bits() & EXPONENT;
    if !(89..2046).contains(&(bits >> 52)) {
        return None;
    }
    let scale = |shift: u64| f64::from_bits(bits - (shift << 52));
    let half = scale(53);
    let min = if COMPENSATE {
        // RoundedScans.lowFits. Find the spacing for the largest
        // possible partial correction. Even the unrounded bound is
        // below 2*min, since that endpoint is itself representable.
        let bound = c.abs() + half * ROWS as f64;
        if !bound.is_finite() || bound >= scale(0) {
            return None;
        }
        // Clamp the exponent so min * 2^-52 stays normal. A smaller c
        // also needs to be an exact multiple of this spacing.
        let min = f64::from_bits((bound.to_bits() & EXPONENT).max(53 << 52));
        if c.abs() < min && (min + c.abs()) - min != c.abs() {
            return None;
        }
        min
    } else {
        0.0
    };
    let center = scale(0) * 1.5;
    let margin = scale(1) - (s.abs() - center).abs();
    if margin == 0.0 {
        return None;
    }
    let (increment, correction, distance) = match floor {
        Some(lo) if lo >= min => {
            deltas::<COMPENSATE, true, true>(left, right, term, center, half, min)?
        }
        Some(_) => deltas::<COMPENSATE, true, false>(left, right, term, center, half, min)?,
        None => deltas::<COMPENSATE, false, false>(left, right, term, center, half, min)?,
    };
    // Nonnegative sums cannot shrink across the margin. Below it all
    // deltas and partial sums are exact multiples of U. Thus |s| > |x|
    // throughout and the original error is precisely (s - next) + x.
    (distance < margin).then(|| Sum(s + increment, c + correction))
}

#[inline(always)]
fn deltas<const COMPENSATE: bool, const ONE_SIDED: bool, const ABOVE_MIN: bool>(
    left: &Block,
    right: &Block,
    term: impl Fn(f64, f64) -> f64,
    center: f64,
    half: f64,
    min: f64,
) -> Option<(f64, f64, f64)> {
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
            // sum of all |error| plus |c| stays strictly below 2*min.
            let usable =
                (!COMPENSATE | ABOVE_MIN | (x.abs() >= min) | (x == 0.0)) & (error.abs() < half);
            invalid[i] |= u64::from(!usable);
            high[i] += delta;
            if COMPENSATE {
                low[i] += error;
            }
            if !ONE_SIDED {
                distance[i] += delta.abs();
            }
        }
    }
    if invalid != [0; WIDTH] {
        return None;
    }
    let high = high.into_iter().sum::<f64>();
    // RoundedScans.oneSided. The errors can have either sign.
    let bound = if ONE_SIDED {
        high.abs()
    } else {
        distance.into_iter().sum()
    };
    // The low additions are exact on an accepted block. Reduce
    // opposite lanes first so the vectorizer can keep the two sums
    // in separate registers throughout the hot loop.
    let [a, b, c, d] = low;
    Some((high, (a + c) + (b + d), bound))
}

#[cfg(test)]
mod tests;
