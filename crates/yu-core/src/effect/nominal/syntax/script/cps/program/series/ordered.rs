//! Summarize consecutive integer updates, preserving the order of the
//! accumulator and of the indices. The caller proves a row is affine.
use super::power::BITS;
use num_bigint::BigInt;
use num_traits::{CheckedAdd, CheckedMul};

/// At offset i from the start of the segment, x becomes
/// bias + slope * i + factor * x.
pub(in super::super) struct Update {
    pub factor: i128,
    pub bias: i128,
    pub slope: i128,
}

impl Update {
    pub fn run(&self, n: usize, x: BigInt) -> Option<BigInt> {
        let n = u32::try_from(n).ok()?;
        if n == 0 {
            return Some(x);
        }
        let row = Block {
            len: 1,
            factor: self.factor,
            bias: self.bias,
            slope: self.slope,
        };
        if let Ok(seed) = i128::try_from(&x)
            && let Some(y) = row.repeat(n).and_then(|b| b.apply(&seed))
        {
            return Some(y.into());
        }
        // Bound every speculative product *before* allocating powers.
        // Each term is < 2^128 * (n+1), and there are at most 2^32
        // terms. ceil(log2(max(1, |factor|))) is exact for powers of 2.
        let bits =
            u64::from(u128::BITS - self.factor.unsigned_abs().saturating_sub(1).leading_zeros());
        let growth = bits * u64::from(n);
        let input = x.bits().max(192);
        // The differences obey delta' = factor * delta + slope.
        // A fixed difference needs no large power, even when n is
        // beyond the budget for materializing the coefficients.
        if growth > 1024 && input + 2 * bits + 34 <= BITS {
            let step = &x * self.factor + self.bias - &x;
            if &step * self.factor + self.slope == step {
                return Some(x + step * n);
            }
        }
        if input + 1 + growth > BITS {
            return None;
        }
        let row = Block {
            len: 1,
            factor: BigInt::from(self.factor),
            bias: BigInt::from(self.bias),
            slope: BigInt::from(self.slope),
        };
        row.repeat(n)?.apply(&x)
    }
}

#[derive(Clone)]
struct Block<T> {
    len: u32,
    factor: T,
    bias: T,
    slope: T,
}

impl<T: Clone + From<u32> + CheckedAdd + CheckedMul> Block<T> {
    // The later block acts on the left, starting self.len indices
    // further on. See Shift.collect and Shift.compose.
    fn then(&self, later: &Self) -> Option<Self> {
        let shift = later.slope.checked_mul(&T::from(self.len))?;
        Some(Self {
            len: self.len.checked_add(later.len)?,
            factor: later.factor.checked_mul(&self.factor)?,
            bias: later
                .bias
                .checked_add(&shift)?
                .checked_add(&later.factor.checked_mul(&self.bias)?)?,
            slope: later
                .slope
                .checked_add(&later.factor.checked_mul(&self.slope)?)?,
        })
    }

    fn repeat(&self, n: u32) -> Option<Self> {
        let mut out = self.clone();
        for bit in (0..n.checked_ilog2()?).rev() {
            out = out.then(&out)?;
            if n & (1 << bit) != 0 {
                out = out.then(self)?;
            }
        }
        Some(out)
    }

    fn apply(&self, x: &T) -> Option<T> {
        self.bias.checked_add(&self.factor.checked_mul(x)?)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn doubling_matches_every_prefix_of_signed_progressions() {
        for p in [-5, -2, -1, 0, 1, 2, 3, 7] {
            for (s, d) in [(0, 0), (1, -2), (-47, 9), (i128::MAX, i128::MIN)] {
                let row = Update {
                    factor: p,
                    bias: s,
                    slope: d,
                };
                for seed in [BigInt::from(17), BigInt::from(-1) << 234usize] {
                    let mut y = seed.clone();
                    for n in 0..136 {
                        assert_eq!(row.run(n, seed.clone()).unwrap(), y);
                        y = y * p + s + BigInt::from(d) * n;
                    }
                }
            }
        }
    }

    #[test]
    fn a_stationary_difference_avoids_building_the_large_power() {
        let step = Update {
            factor: 3,
            bias: 1,
            slope: -2,
        };
        assert_eq!(step.run(2_500_000, BigInt::from(0)), Some(2_500_000.into()));
        assert!(step.run(1 << 20, BigInt::from(1)).is_none());
    }
}
