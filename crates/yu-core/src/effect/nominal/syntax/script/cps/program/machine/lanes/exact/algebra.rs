//! Exact dyadics in the basis 1, i, i², old[0], ..., old[3].
//! i is the row number within a traversal. An unrepresentable
//! coefficient rejects this calculation even if it might cancel later.
use super::*;

/// 2^scale (a + b i + c i²) plus an integer combination of old
/// fields. A coefficient of one on a field does not force its value
/// to line up with the unit of the polynomial until its bound is known.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub(super) struct Form {
    terms: [i64; 3],
    weights: [i64; MAX_FIELDS],
    scale: i32,
}

impl Form {
    pub fn constant(x: i64) -> Self {
        let mut f = Self::default();
        f.terms[0] = x;
        f.normalized()
    }

    pub fn real(bits: i64) -> Option<Self> {
        let exp = (bits >> 52) & 2047;
        if exp == 2047 {
            return None;
        }
        let mut n = bits & ((1 << 52) - 1);
        if exp != 0 {
            n |= 1 << 52;
        }
        let mut f = Self::constant(if bits < 0 { -n } else { n });
        if n != 0 {
            f.scale += exp.max(1) as i32 - 1075;
        }
        Some(f)
    }

    pub fn index(first: i64) -> Self {
        let mut f = Self::default();
        f.terms[0] = first;
        f.terms[1] = 1;
        f
    }

    pub fn seed(k: usize) -> Self {
        let mut f = Self::default();
        f.weights[k] = 1;
        f
    }

    pub fn independent(self) -> bool {
        self.weights.iter().all(|&x| x == 0)
    }

    pub fn add(self, rhs: Self, sub: bool) -> Option<Self> {
        if rhs == Self::default() {
            return Some(self);
        }
        let scale = if self.terms == [0; 3] {
            rhs.scale
        } else if rhs.terms == [0; 3] {
            self.scale
        } else {
            self.scale.min(rhs.scale)
        };
        let mut out = Self {
            scale,
            ..Self::default()
        };
        for ((z, a), b) in out.terms.iter_mut().zip(self.terms).zip(rhs.terms) {
            let a = align(a, self.scale - scale)?;
            let b = align(b, rhs.scale - scale)?;
            *z = if sub {
                a.checked_sub(b)?
            } else {
                a.checked_add(b)?
            };
        }
        for ((z, a), b) in out.weights.iter_mut().zip(self.weights).zip(rhs.weights) {
            *z = if sub {
                a.checked_sub(b)?
            } else {
                a.checked_add(b)?
            };
        }
        Some(out.normalized())
    }

    fn integer(self) -> Option<i64> {
        if self.independent() && self.terms[1..] == [0, 0] {
            align(self.terms[0], self.scale)
        } else {
            None
        }
    }

    pub fn mul(self, rhs: Self) -> Option<Self> {
        let mut out = Self {
            scale: self.scale.checked_add(rhs.scale)?,
            ..Self::default()
        };
        for (i, &a) in self.terms.iter().enumerate().filter(|&(_, x)| *x != 0) {
            for (j, &b) in rhs.terms.iter().enumerate().filter(|&(_, x)| *x != 0) {
                if i + j > 2 {
                    return None;
                }
                let t = &mut out.terms[i + j];
                *t = t.checked_add(a.checked_mul(b)?)?;
            }
        }
        let (linear, factor) = if !self.independent() {
            (self, rhs.integer()?)
        } else if !rhs.independent() {
            (rhs, self.integer()?)
        } else {
            return Some(out.normalized());
        };
        for (z, a) in out.weights.iter_mut().zip(linear.weights) {
            *z = a.checked_mul(factor)?;
        }
        Some(out.normalized())
    }

    /// Absolute bound for the exact integer in units of a common
    /// power of two. Verify each instruction before relying on the
    /// form at a consumer. Subtraction may then cancel known terms.
    pub fn bound(self, end: usize, old: &[Bound; MAX_FIELDS]) -> Option<Bound> {
        if !(-1074..=970).contains(&self.scale) {
            return None;
        }
        let i = i128::try_from(end.checked_sub(1)?).ok()?;
        let [a, b, c, ..] = self.terms;
        let size = (i128::from(c).abs().checked_mul(i)? + i128::from(b).abs())
            .checked_mul(i)?
            .checked_add(i128::from(a).abs())?;
        let mut bound = Bound::new(size, self.scale)?;
        for (&k, &s) in self.weights.iter().zip(old) {
            if k != 0 {
                bound = bound.plus(Bound::new(
                    i128::from(k).abs() * i128::from(s.size),
                    s.scale,
                )?)?;
            }
        }
        Some(bound)
    }

    pub fn offset(mut self, by: usize) -> Option<Self> {
        if by == 0 {
            return Some(self);
        }
        let d = i64::try_from(by).ok()?;
        let slope = self.terms[1];
        let change = self.terms[2].checked_mul(d)?;
        self.terms[0] = self.terms[0].checked_add(slope.checked_add(change)?.checked_mul(d)?)?;
        self.terms[1] = slope.checked_add(change.checked_mul(2)?)?;
        Some(self.normalized())
    }

    /// RegisterCalls.index_sum and index_square_sum. The runtime caps
    /// the window at MAX_CELLS, so both moments fit in i128.
    pub fn total(self, start: usize, end: usize) -> Option<Self> {
        if !self.independent() || start > end || end > MAX_CELLS {
            return None;
        }
        let moments = |n: i128| [n, n * (n - 1) / 2, n * (n - 1) * (2 * n - 1) / 6];
        let mut sum = 0i128;
        for ((a, b), c) in moments(end as i128)
            .into_iter()
            .zip(moments(start as i128))
            .zip(self.terms)
        {
            sum = sum.checked_add((a - b).checked_mul(i128::from(c))?)?;
        }
        let mut out = Self::constant(i64::try_from(sum).ok()?);
        if sum != 0 {
            out.scale = out.scale.checked_add(self.scale)?;
        }
        Some(out)
    }

    pub fn nonzero_constant(self) -> bool {
        self.independent() && self.terms[1..] == [0, 0] && self.terms[0] != 0
    }

    /// The bound on the absolute sum of the terms also covers the
    /// multiplication and addition used to materialize an affine map.
    pub fn line(self, start: usize, end: usize, positive_zero: bool) -> Option<(f64, f64)> {
        if !self.independent() || self.terms[2] != 0 {
            return None;
        }
        if !positive_zero {
            let mut until = end;
            if self.test(Arithmetic::Eq, start, &mut until)? || until != end {
                return None;
            }
        }
        Some((self.real_term(0)?, self.real_term(1)?))
    }

    pub fn bits(self) -> Option<i64> {
        if !self.independent() || self.terms[1..] != [0, 0] {
            return None;
        }
        Some(self.real_term(0)?.to_bits() as i64)
    }

    fn real_term(self, index: usize) -> Option<f64> {
        let bits: u64 = match self.scale {
            -1074..=-1023 => 1 << (self.scale + 1074),
            -1022..=970 => ((self.scale + 1023) as u64) << 52,
            _ => return None,
        };
        if self.terms[index].unsigned_abs() > MAX {
            return None;
        }
        Some(self.terms[index] as f64 * f64::from_bits(bits))
    }

    /// Determine a maximal constant prefix of a comparison of two
    /// affine inputs. A changing equality has at most one true row.
    pub fn test(self, op: Arithmetic, start: usize, end: &mut usize) -> Option<bool> {
        if !self.independent() || self.terms[2] != 0 {
            return None;
        }
        let (a, b) = (i128::from(self.terms[0]), i128::from(self.terms[1]));
        let at = |i: usize| a + b * i as i128;
        if op == Arithmetic::Eq {
            if b != 0
                && a % b == 0
                && let Ok(k) = usize::try_from(-a / b)
                && k >= start
                && k < *end
            {
                *end = if k == start { k + 1 } else { k };
            }
            return Some(at(start) == 0);
        }
        let test = |i| {
            if op == Arithmetic::Less {
                at(i) < 0
            } else {
                at(i) > 0
            }
        };
        let result = test(start);
        if test(*end - 1) != result {
            let (mut lo, mut hi) = (start, *end - 1);
            while hi - lo > 1 {
                let mid = lo + (hi - lo) / 2;
                if test(mid) == result {
                    lo = mid;
                } else {
                    hi = mid;
                }
            }
            *end = hi;
        }
        Some(result)
    }

    fn normalized(mut self) -> Self {
        let shift = self.terms.iter().map(|n| n.trailing_zeros()).min().unwrap();
        if shift == 64 {
            self.scale = 0;
            return self;
        }
        for x in &mut self.terms {
            *x >>= shift;
        }
        self.scale += shift as i32;
        self
    }
}

fn align(value: i64, shift: i32) -> Option<i64> {
    if value == 0 {
        return Some(0);
    }
    if !(0..=62).contains(&shift) {
        return None;
    }
    value.checked_mul(1 << shift)
}

const MAX: u64 = 1 << 53;

#[derive(Clone, Copy, Default)]
pub(super) struct Bound {
    size: i64,
    scale: i32,
}

impl Bound {
    pub const ZERO: Self = Self { size: 0, scale: 0 };

    pub fn magnitude(self) -> Option<f64> {
        let mut f = Form::default();
        f.terms[0] = self.size;
        f.scale = self.scale;
        f.real_term(0)
    }

    pub fn small_integer(self) -> bool {
        (0..=53).contains(&self.scale) && self.size <= 1_i64 << (53 - self.scale)
    }

    pub fn integer(max: i64) -> Option<Self> {
        Self::new(i128::from(max), 0)
    }

    fn new(size: i128, scale: i32) -> Option<Self> {
        if size == 0 {
            return Some(Self::default());
        }
        if !(0..=i128::from(MAX)).contains(&size) || !(-1074..=970).contains(&scale) {
            return None;
        }
        Some(Self {
            size: size as i64,
            scale,
        })
    }

    pub fn plus(self, rhs: Self) -> Option<Self> {
        self.combine(rhs, |a, b| a + b)
    }

    pub fn cover(self, rhs: Self) -> Option<Self> {
        self.combine(rhs, i128::max)
    }

    fn combine(self, rhs: Self, size: fn(i128, i128) -> i128) -> Option<Self> {
        if self.size == 0 {
            return Some(rhs);
        }
        if rhs.size == 0 {
            return Some(self);
        }
        let scale = self.scale.min(rhs.scale);
        let a = align(self.size, self.scale - scale)?;
        let b = align(rhs.size, rhs.scale - scale)?;
        Self::new(size(i128::from(a), i128::from(b)), scale)
    }

    pub fn times(self, rhs: Self) -> Option<Self> {
        Self::new(
            i128::from(self.size) * i128::from(rhs.size),
            self.scale + rhs.scale,
        )
    }

    pub fn repeated(self, n: usize) -> Option<Self> {
        Self::new(i128::from(self.size) * n as i128, self.scale)
    }
}
