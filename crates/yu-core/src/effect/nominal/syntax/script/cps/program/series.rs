//! Exact integer arithmetic for a counted, affine, simultaneous update.
//! Both ordinary integer tails and continuation-carrying cycles lower to
//! this straight-line code. Keep *all* intermediate operations, even dead
//! ones. A word-sized result alone cannot certify word-sized intermediates.
use super::Arithmetic;
use smallvec::SmallVec;
mod action;
pub(super) use action::Action;
mod ordered;
pub(super) use ordered::Update;
mod power;

pub(super) const WIDTH: usize = 8;
const OPS: usize = 24;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Input {
    Slot(u8),
    Literal(i32),
}
use Input::*;

#[derive(Debug)]
struct Step {
    op: Arithmetic,
    x: Input,
    y: Input,
}

pub(super) enum Batch<T> {
    Checked(T),
    Wide(Vec<num_bigint::BigInt>),
}

#[derive(Debug, Default)]
pub(super) struct Series {
    code: SmallVec<[Step; 8]>,
    result: SmallVec<[Input; WIDTH]>,
}

impl Series {
    pub fn push(&mut self, op: Arithmetic, mut x: Input, mut y: Input) -> Option<Input> {
        if self.code.len() == OPS {
            return None;
        }
        match op {
            Arithmetic::Add | Arithmetic::Sub => {}
            Arithmetic::Mul => {
                if matches!(x, Literal(_)) {
                    std::mem::swap(&mut x, &mut y);
                }
                if !matches!(y, Literal(_)) {
                    return None;
                }
            }
            _ => return None,
        }
        let slot = WIDTH + self.code.len();
        self.code.push(Step { op, x, y });
        Some(Slot(slot as u8))
    }

    pub fn finish(mut self, result: &[Input]) -> Self {
        debug_assert!(result.len() <= WIDTH);
        self.result.extend_from_slice(result);
        self
    }

    // Counted edges require a syntactically verified shift of the
    // previous index, including when its slot changes between callees.
    pub fn shift(&self, from: Input, to: Input) -> Option<i64> {
        let Slot(j) = to else { return None };
        let s = self.code.get((j as usize).checked_sub(WIDTH)?)?;
        match (s.op, s.x, s.y) {
            (Arithmetic::Add, x, Literal(c)) | (Arithmetic::Add, Literal(c), x) if x == from => {
                Some(i64::from(c))
            }
            (Arithmetic::Sub, x, Literal(c)) if x == from => Some(-i64::from(c)),
            _ => None,
        }
    }

    pub fn run(&self, initial: &[i64], count: usize) -> Option<[i64; WIDTH]> {
        match self.batch(initial, count, false)? {
            Batch::Checked(out) => Some(out),
            Batch::Wide(_) => unreachable!(),
        }
    }

    pub fn batch(
        &self,
        initial: &[i64],
        count: usize,
        allow_wide: bool,
    ) -> Option<Batch<[i64; WIDTH]>> {
        if let Some(out) = self.differences(initial, count) {
            return Some(Batch::Checked(out));
        }
        self.powers(initial, count, allow_wide)
    }

    // Evaluate the constant column with bias, and all difference or
    // basis columns without it. A multiplier is never an offset.
    fn column(&self, v: &mut [i64; WIDTH + OPS], bias: bool) -> Option<[i64; WIDTH]> {
        let read = |v: &[i64], x: Input| match x {
            Slot(j) => v[j as usize],
            Literal(c) => {
                if bias {
                    i64::from(c)
                } else {
                    0
                }
            }
        };
        for (j, s) in self.code.iter().enumerate() {
            let a = read(v, s.x);
            let value = match (s.op, s.y) {
                (Arithmetic::Add, y) => a.checked_add(read(v, y))?,
                (Arithmetic::Sub, y) => a.checked_sub(read(v, y))?,
                (Arithmetic::Mul, Literal(c)) => a.checked_mul(i64::from(c))?,
                _ => unreachable!(),
            };
            v[WIDTH + j] = value;
        }
        let mut out = [0; WIDTH];
        for (dst, &x) in out.iter_mut().zip(&self.result) {
            *dst = read(v, x);
        }
        Some(out)
    }

    /// For F(v) = A v + b the first difference is F(v) - v.
    /// Every subsequent difference is (A - I) times the previous one.
    /// Once a column is zero, all higher columns vanish for this input.
    fn differences(&self, initial: &[i64], count: usize) -> Option<[i64; WIDTH]> {
        let width = initial.len();
        debug_assert_eq!(width, self.result.len());
        let n = u64::from(u32::try_from(count).ok()?);
        if n == 0 {
            return None;
        }
        let mut v = [0i64; WIDTH + OPS];
        v[..width].copy_from_slice(initial);
        let mut limits = [(0i64, 0i64); OPS];
        let mut answer = [0i64; WIDTH];
        answer[..width].copy_from_slice(initial);
        let mut last = 1u64;
        for degree in 0..=width {
            // Operations are evaluated at entries 0..n-1. Their kth
            // coefficient therefore ranges from 0 to C(n-1,k) for k>0.
            let output = self.column(&mut v, degree == 0)?;
            for (j, &value) in v[WIDTH..WIDTH + self.code.len()].iter().enumerate() {
                if degree == 0 {
                    limits[j] = (value, value);
                } else {
                    let (low, high) = &mut limits[j];
                    let bound = if value < 0 { low } else { high };
                    *bound = add(*bound, value, i128::from(last))?;
                }
            }

            // Read every actual before replacing the parameter column.
            let mut delta = [0i64; WIDTH];
            let mut done = true;
            for j in 0..width {
                delta[j] = output[j].checked_sub(v[j])?;
                done &= delta[j] == 0;
            }
            if done {
                return Some(answer);
            }
            // last = C(n-1, degree). Choose the next answer weight
            // and recover the next bound by Pascal's rule. The product
            // can overflow before division even if the quotient fits.
            let k = degree as u64 + 1;
            let choose = if degree == 0 {
                n
            } else if let Some(product) = last.checked_mul(n) {
                product / k
            } else {
                (u128::from(last) * u128::from(n) / u128::from(k))
                    .try_into()
                    .ok()?
            };
            last = choose.checked_sub(last)?;
            for j in 0..width {
                answer[j] = add(answer[j], delta[j], i128::from(choose))?;
                v[j] = delta[j];
            }
            if k == n {
                return Some(answer);
            }
        }
        None
    }
}

/// The caller establishes that every intermediate is affine in the
/// item and checks both endpoints. Bound all partial sums as well.
pub(super) struct RangeSum {
    pub first: i64,
    pub len: usize,
    pub seed: i64,
    pub subtract: bool,
}

impl RangeSum {
    pub fn checked(self, mut endpoint: impl FnMut(i64) -> Option<i64>) -> Option<i64> {
        let Self {
            first,
            len,
            seed,
            subtract,
        } = self;
        let mut signed = |x| {
            let value = i128::from(endpoint(x)?);
            Some(if subtract { -value } else { value })
        };
        let n = u32::try_from(len).ok()?;
        let a = signed(first)?;
        let b = signed(first.checked_add(i64::from(n.checked_sub(1)?))?)?;
        let n = i128::from(n);
        let seed = i128::from(seed);
        // Check every prefix of the outer fold too, including when the
        // contributions change sign. No cancellation can hide overflow.
        i64::try_from(seed + a.min(b).min(0) * n).ok()?;
        i64::try_from(seed + a.max(b).max(0) * n).ok()?;
        (seed + (a + b) * n / 2).try_into().ok()
    }
}

// Both multipliers are bounded by u64::MAX. Even after adding an
// arbitrary i64, the signed product fits in i128.
fn add(base: i64, coefficient: i64, weight: i128) -> Option<i64> {
    (i128::from(base) + i128::from(coefficient) * weight)
        .try_into()
        .ok()
}

#[test]
fn a_binomial_weight_can_fit_after_a_wide_product() {
    let mut code = Series::default();
    let x = code.push(Arithmetic::Add, Slot(0), Literal(1)).unwrap();
    let y = code.push(Arithmetic::Add, Slot(1), Slot(0)).unwrap();
    let z = code.push(Arithmetic::Add, Slot(2), Slot(1)).unwrap();
    let code = code.finish(&[x, y, z]);
    for n in [1i128, 2, 3, 64, 3_500_000, 4_000_000] {
        let a = n * (n - 1) / 2;
        let b = a * (n - 2) / 3;
        if n == 3_500_000 {
            assert!(3 * b > i128::from(u64::MAX) && b <= i128::from(i64::MAX));
        }
        let result = code.differences(&[0, 0, 0], n as usize);
        match i64::try_from(b) {
            Ok(b) => assert_eq!(result.unwrap()[..3], [n as i64, a as i64, b]),
            Err(_) => assert!(result.is_none()),
        }
    }
}
