//! Compose simultaneous updates, including their translations, by squaring.
//! The last coordinate is 1. Coefficients are never inferred from samples.
use super::*;
use num_bigint::BigInt;
use num_traits::{One, Zero};

const DIM: usize = WIDTH + 1;
type Row = [i64; DIM];
type Matrix = [Row; DIM];
type Bounds = (i64, i64);

// Short checked loops can cost less than forming all basis columns
// and proving the intermediate bounds.
const MIN_STEPS: usize = 256;

impl Series {
    fn matrix(&self, width: usize) -> Option<Matrix> {
        debug_assert_eq!(width, self.result.len());
        let mut m = [[0; DIM]; DIM];
        for j in 0..=width {
            let mut v = [0; WIDTH + OPS];
            if j < width {
                v[j] = 1;
            }
            let out = self.column(&mut v, j == width)?;
            for i in 0..width {
                m[i][j] = out[i];
            }
        }
        m[width][width] = 1;
        Some(m)
    }

    #[inline(never)]
    pub(super) fn powers(
        &self,
        initial: &[i64],
        count: usize,
        allow_wide: bool,
    ) -> Option<Batch<[i64; WIDTH]>> {
        if count < MIN_STEPS {
            return None;
        }
        let base = self.matrix(initial.len())?;
        if let Some(out) = self.checked_power(&base, initial, count) {
            return Some(Batch::Checked(out));
        }
        if allow_wide {
            return Self::wide_power(&base, initial, count).map(Batch::Wide);
        }
        None
    }

    fn checked_power(&self, base: &Matrix, initial: &[i64], count: usize) -> Option<[i64; WIDTH]> {
        let width = initial.len();
        let d = width + 1;
        let mut m = *base;
        let mut x = [0; DIM];
        x[..width].copy_from_slice(initial);
        x[width] = 1;
        let mut bounds = x.map(|a| (a, a));
        let mut left = count;
        loop {
            if left & 1 != 0 {
                let old = x;
                for i in 0..width {
                    x[i] = dot(&m[i][..d], |j| old[j])?;
                }
            }
            // At power p the box already covers entries 0..p-1.
            // The image by M^p covers p..2p-1. Compute every bound
            // with the same old box, even for a permutation.
            if left == 1 && count.is_power_of_two() {
                break;
            }
            let old = bounds;
            for i in 0..width {
                let row = &m[i][..d];
                let lo = dot(row, |j| if row[j] < 0 { old[j].1 } else { old[j].0 })?;
                let hi = dot(row, |j| if row[j] < 0 { old[j].0 } else { old[j].1 })?;
                bounds[i] = (old[i].0.min(lo), old[i].1.max(hi));
            }
            left >>= 1;
            if left == 0 {
                break;
            }
            let old = m;
            for i in 0..width {
                for j in 0..d {
                    m[i][j] = dot(&old[i][..d], |k| old[k][j])?;
                }
            }
        }
        self.verify(&bounds[..width])?;
        Some(std::array::from_fn(|i| if i < width { x[i] } else { 0 }))
    }

    // Check even dead values and expressions that cancel during
    // symbolic matrix construction, in program order.
    fn verify(&self, initial: &[Bounds]) -> Option<()> {
        let mut v = [(0, 0); WIDTH + OPS];
        v[..initial.len()].copy_from_slice(initial);
        for (j, s) in self.code.iter().enumerate() {
            let read = |x| match x {
                Slot(i) => v[i as usize],
                Literal(c) => (i64::from(c), i64::from(c)),
            };
            let (a, b) = read(s.x);
            let (c, d) = read(s.y);
            v[WIDTH + j] = match s.op {
                Arithmetic::Add => (a.checked_add(c)?, b.checked_add(d)?),
                Arithmetic::Sub => (a.checked_sub(d)?, b.checked_sub(c)?),
                Arithmetic::Mul => {
                    debug_assert_eq!(c, d);
                    let (x, y) = (a.checked_mul(c)?, b.checked_mul(c)?);
                    (x.min(y), x.max(y))
                }
                _ => unreachable!(),
            };
        }
        Some(())
    }

    /// Only ordinary unobserved tails may skip the transition from
    /// machine words to arbitrary precision integers. Never use for a
    /// captured continuation or as a range endpoint certificate.
    fn wide_power(base: &Matrix, initial: &[i64], mut count: usize) -> Option<Vec<BigInt>> {
        if !(MIN_STEPS..=1 << 20).contains(&count) || initial.len() > 4 {
            return None;
        }
        let d = initial.len() + 1;
        let mut m: Vec<_> = base[..d]
            .iter()
            .flat_map(|r| r[..d].iter().copied().map(BigInt::from))
            .collect();
        let mut x: Vec<_> = initial.iter().copied().map(BigInt::from).collect();
        x.push(BigInt::one());
        let mut growing = false;
        while count > 0 {
            // A huge eigenvalue can be irrelevant to these arguments.
            // Before the first expensive square, require evidence that
            // the actual orbit also needs more than a machine word.
            let check = !growing && m.iter().any(|c| c.bits() > 1024);
            if check || count & 1 != 0 {
                let next = product(&m, &x, d, 1)?;
                if check && next.iter().all(|v| v.bits() <= 64) {
                    return None;
                }
                growing |= check;
                if count & 1 != 0 {
                    x = next;
                }
            }
            count >>= 1;
            if count != 0 {
                m = product(&m, &m, d, d)?;
            }
        }
        x.pop();
        Some(x)
    }
}

fn dot(row: &[i64], value: impl Fn(usize) -> i64) -> Option<i64> {
    let mut total = 0i128;
    for (j, &c) in row.iter().enumerate() {
        if c != 0 {
            total = total.checked_add(i128::from(c) * i128::from(value(j)))?;
        }
    }
    total.try_into().ok()
}

// Bound speculative work even for a small answer with huge coefficients.
// A product of nonzero a-bit and b-bit operands needs at least a+b-1 bits.
fn product(m: &[BigInt], rhs: &[BigInt], d: usize, cols: usize) -> Option<Vec<BigInt>> {
    const BITS: u64 = 1 << 20;
    let mut out = vec![BigInt::zero(); d * cols];
    for (row, dest) in m.chunks_exact(d).zip(out.chunks_exact_mut(cols)) {
        for (a, src) in row.iter().zip(rhs.chunks_exact(cols)) {
            if a.is_zero() {
                continue;
            }
            for (sum, b) in dest.iter_mut().zip(src) {
                if b.is_zero() {
                    continue;
                }
                if a.bits() + b.bits() > BITS + 1 {
                    return None;
                }
                if a.is_one() {
                    *sum += b;
                } else {
                    *sum += a * b;
                }
                if sum.bits() > BITS {
                    return None;
                }
            }
        }
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use Arithmetic::*;

    #[test]
    fn small_integer_maps_match_every_entry_and_the_full_wide_result() {
        // Both translations and varying signs. The set includes affine
        // involutions, expanding recurrences and nontrivial fixed points.
        let mut accepted = 0;
        for a in -1i32..=1 {
            for b in -1i32..=1 {
                for c in -1i32..=1 {
                    for d in -1i32..=1 {
                        let mut code = Series::default();
                        let mut row = |u, v, bias| {
                            let x = code.push(Mul, Literal(u), Slot(0)).unwrap();
                            let y = code.push(Mul, Slot(1), Literal(v)).unwrap();
                            let sum = code.push(Add, x, y).unwrap();
                            code.push(Add, Literal(bias), sum).unwrap()
                        };
                        let out = [row(a, b, 7), row(c, d, -5)];
                        let code = code.finish(&out);
                        for n in [256, 257, 513] {
                            let mut x = BigInt::from(-9);
                            let mut y = BigInt::from(11);
                            let mut fits = true;
                            for _ in 0..n {
                                let p = a * &x;
                                let q = &y * b;
                                let r = c * &x;
                                let s = &y * d;
                                let u = &p + &q;
                                let v = &r + &s;
                                (x, y) = (&u + 7, &v - 5);
                                fits &= [&p, &q, &r, &s, &u, &v, &x, &y]
                                    .into_iter()
                                    .all(|z| i64::try_from(z).is_ok());
                            }
                            let seed = [-9, 11];
                            let base = code.matrix(2).unwrap();
                            if let Some(small) = code.checked_power(&base, &seed, n) {
                                assert!(fits);
                                assert_eq!(x, BigInt::from(small[0]));
                                assert_eq!(y, BigInt::from(small[1]));
                                accepted += 1;
                            }
                            assert_eq!(Series::wide_power(&base, &seed, n).unwrap(), [x, y]);
                        }
                    }
                }
            }
        }
        assert!(accepted >= 90);
    }

    #[test]
    fn limit_speculation_even_when_the_final_result_would_cancel() {
        let mut code = Series::default();
        let twice = code.push(Mul, Slot(0), Literal(2)).unwrap();
        let code = code.finish(&[twice]);
        let base = code.matrix(1).unwrap();
        assert!(Series::wide_power(&base, &[1], (1 << 20) + 1).is_none());
        assert!(Series::wide_power(&base, &[0], 4096).is_none());
        let big = BigInt::one() << (1usize << 19);
        assert!(product(std::slice::from_ref(&big), std::slice::from_ref(&big), 1, 1).is_none());
    }
}
