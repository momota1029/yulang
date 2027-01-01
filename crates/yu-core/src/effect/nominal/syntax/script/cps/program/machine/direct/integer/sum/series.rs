//! Sum a complete monotone counted fold only if every original step
//! succeeds. Otherwise the checked loop starts at the same arguments.
use super::*;
use real::IntegerDivision::{Quotient, Remainder};

impl Fold {
    pub(super) fn series(&self, start: i64, seed: i64) -> Option<(i64, i64, usize)> {
        let (end, count) = self.extent(start)?;
        let last = end.checked_sub(self.delta)?;
        let mut room = (i64::MAX as u64).checked_sub(seed.unsigned_abs())?;
        let mut sum = i128::from(seed);
        for &term in &self.terms {
            // A scaled progression reaches its extremes at the endpoints.
            // This checks every multiplication before taking a quotient.
            let a = start.checked_mul(term.scale)?;
            let b = last.checked_mul(term.scale)?;
            let (lo, hi) = (a.min(b), a.max(b));
            let mut bound = lo.unsigned_abs().max(hi.unsigned_abs());
            if let Some((op, divisor)) = term.division {
                if divisor == 0 || (divisor == -1 && lo == i64::MIN) {
                    return None;
                }
                let m = divisor.unsigned_abs();
                bound = match op {
                    Quotient => bound / m,
                    Remainder => bound.min(m - 1),
                };
            }
            // Charge every term at its maximum magnitude on every
            // iteration. No cancellation can hide a failing prefix.
            room = room.checked_sub(bound.checked_mul(count as u64)?)?;
            let value = term.total(i128::from(lo), i128::from(hi), count as i128);
            sum += if term.subtract { -value } else { value };
        }
        Some((end, i64::try_from(sum).ok()?, count))
    }

    fn extent(&self, start: i64) -> Option<(i64, usize)> {
        extent(self.test, self.expected, self.stop, self.delta, start)
    }
}

pub(super) fn extent(
    test: Arithmetic,
    expected: bool,
    stop: i64,
    delta: i64,
    start: i64,
) -> Option<(i64, usize)> {
    use Arithmetic::*;
    // First integer on the exit side of a strict comparison.
    let edge = match (test, expected) {
        (Less, true) if delta > 0 => stop,
        (Greater, true) if delta < 0 => stop,
        (Less, false) if delta < 0 => stop.checked_sub(1)?,
        (Greater, false) if delta > 0 => stop.checked_add(1)?,
        (Eq, false) => stop,
        _ => return None,
    };
    if delta == 0 || (edge > start) != (delta > 0) {
        return None;
    }
    let distance = edge.abs_diff(start);
    let stride = delta.unsigned_abs();
    if matches!(test, Eq) && !distance.is_multiple_of(stride) {
        return None;
    }
    let count = distance.div_ceil(stride);
    // Leave short runs alone and bound the i128 moments and
    // logical instruction counts (at most 32 operations per step).
    if !(32..=u32::MAX as u64).contains(&count) || count > (usize::MAX / 64) as u64 {
        return None;
    }
    let end = i128::from(start) + i128::from(count) * i128::from(delta);
    Some((i64::try_from(end).ok()?, count as usize))
}

impl Term {
    fn total(self, lo: i128, hi: i128, count: i128) -> i128 {
        let sum = (lo + hi) * count / 2;
        let Some((op, divisor)) = self.division else {
            return sum;
        };
        let m = i128::from(divisor).abs();
        let step = (hi - lo) / (count - 1);
        // Truncation toward zero is odd. Reverse and negate the
        // negative portion before summing nonnegative quotients.
        let q = if lo >= 0 {
            floors(count, step, lo, m)
        } else if hi <= 0 {
            -floors(count, step, -hi, m)
        } else {
            let negative = (-lo + step - 1) / step;
            let first = lo + negative * step;
            floors(count - negative, step, first, m) - floors(negative, step, step - first, m)
        };
        match op {
            Quotient if divisor < 0 => -q,
            Quotient => q,
            Remainder => sum - m * q,
        }
    }
}

// Sum floor((a*i + b)/m), 0 <= i < n, by Euclidean reduction.
// n <= 2^32-1 and the original numerators are at most 2^63.
// Every extracted part is nonnegative and bounded by the initial
// sum (< 2^96). After reduction both a and b are below m <= 2^63.
fn floors(mut n: i128, mut a: i128, mut b: i128, mut m: i128) -> i128 {
    let mut sum = 0;
    loop {
        if a >= m {
            sum += n * (n - 1) / 2 * (a / m);
            a %= m;
        }
        if b >= m {
            sum += n * (b / m);
            b %= m;
        }
        // Count the lattice points by quotient instead of index.
        // With L = a*n+b and j = 1..floor(L/m), the number of
        // indices with a*i+b >= m*j is floor((L-m*j)/a).
        let limit = a * n + b;
        if limit < m {
            return sum;
        }
        n = limit / m;
        b = limit % m;
        std::mem::swap(&mut a, &mut m);
    }
}

#[cfg(test)]
mod tests;
