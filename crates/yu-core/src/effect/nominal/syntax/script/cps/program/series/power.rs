//! Compose simultaneous updates, including their translations, by squaring.
//! The last coordinate is 1. Coefficients are never inferred from samples.
use super::*;
use num_bigint::BigInt;
use num_traits::{One, Zero};

mod minimal;

pub(super) const BITS: u64 = 1 << 20;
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
        // Probe up to nine steps for a short translated period. If the
        // endpoint checks pass, no matrix needs to be formed or squared.
        if let Some(out) = self.orbit(initial, count) {
            return Some(Batch::Checked(out));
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

    // The full matrix can grow exponentially even on a bounded orbit.
    // If F(x_p)-x_p = F(x_0)-x_0 then h = x_p-x_0 satisfies A h = h.
    // Hence x_(qp+r) = x_r + q h. For fixed r every intermediate
    // operation is affine in q too. Check both extreme full periods,
    // then execute any remaining steps without extrapolating them.
    fn orbit(&self, initial: &[i64], count: usize) -> Option<[i64; WIDTH]> {
        debug_assert!(count >= MIN_STEPS);
        let w = initial.len();
        let mut v = [0; WIDTH + OPS];
        v[..w].copy_from_slice(initial);
        let first = self.column(&mut v, true)?;
        v[..w].copy_from_slice(&first[..w]);
        let sub = |x: i64, y: i64| i128::from(x) - i128::from(y);
        for p in 1..=8 {
            let next = self.column(&mut v, true)?;
            if (0..w).all(|i| sub(next[i], v[i]) == sub(first[i], initial[i])) {
                let last = i128::from(u32::try_from(count / p - 1).ok()?);
                for i in 0..w {
                    let x = initial[i];
                    v[i] = (i128::from(x) + last * sub(v[i], x)).try_into().ok()?;
                }
                for _ in 0..p + count % p {
                    let out = self.column(&mut v, true)?;
                    v[..w].copy_from_slice(&out[..w]);
                }
                return Some(std::array::from_fn(|i| v[i]));
            }
            v[..w].copy_from_slice(&next[..w]);
        }
        None
    }

    fn checked_power(&self, base: &Matrix, initial: &[i64], count: usize) -> Option<[i64; WIDTH]> {
        let width = initial.len();
        let mut x = [0; DIM];
        x[..width].copy_from_slice(initial);
        x[width] = 1;
        let mut action = Checked {
            width,
            matrix: *base,
            bounds: x.map(|a| (a, a)),
        };
        action.repeat(&mut x, count)?;
        // The final power covers a whole prefix only at a power of two.
        if !count.is_power_of_two() && count != 0 {
            action.extend_bounds()?;
        }
        self.verify(&action.bounds[..width])?;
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

    pub(in super::super) fn can_widen(initial: &[i64], count: usize) -> bool {
        (1..=1 << 20).contains(&count) && initial.len() <= 4
    }

    // On short forwarding paths the alternatives are walking the branch
    // graph and, after the first overflow, materializing a continuation.
    // After a difference miss, try the small straight-line body instead.
    pub(in super::super) fn forward(
        &self,
        initial: &[i64],
        count: usize,
        allow_wide: bool,
    ) -> Option<Batch<[i64; WIDTH]>> {
        let batch = self.batch(initial, count, allow_wide);
        if batch.is_some() || !allow_wide || count >= MIN_STEPS {
            return batch;
        }
        let w = initial.len();
        let mut scratch = [0; WIDTH + OPS];
        scratch[..w].copy_from_slice(initial);
        for _ in 0..count {
            let Some(next) = self.column(&mut scratch, true) else {
                // No effects occur within a cycle. Start from the original
                // seeds so large late terms do not obscure a small relation.
                return Self::wide_power(&self.matrix(w)?, initial, count).map(Batch::Wide);
            };
            scratch[..w].copy_from_slice(&next[..w]);
        }
        Some(Batch::Checked(std::array::from_fn(|i| scratch[i])))
    }

    /// Exact integer coordinates of unobserved tails only. A continuation
    /// is never a coordinate. Not a certificate for range endpoints.
    fn wide_power(base: &Matrix, initial: &[i64], count: usize) -> Option<Vec<BigInt>> {
        if !Self::can_widen(initial, count) {
            return None;
        }
        if let Some(reduced) = minimal::Reduction::find(base, initial)
            && let Some(result) = reduced.evaluate(count)
        {
            return Some(result);
        }
        let d = initial.len() + 1;
        let matrix = base[..d]
            .iter()
            .flat_map(|r| r[..d].iter().copied().map(BigInt::from))
            .collect();
        let mut x: Vec<_> = initial.iter().copied().map(BigInt::from).collect();
        x.push(BigInt::one());
        Wide {
            d,
            matrix,
            growing: false,
        }
        .repeat(&mut x, count)?;
        x.pop();
        Some(x)
    }
}

struct Checked {
    width: usize,
    matrix: Matrix,
    bounds: [Bounds; DIM],
}

impl Checked {
    // At power p the box covers entries 0..p-1. Its image covers
    // p..2p-1. Even permutations must use the same old box.
    fn extend_bounds(&mut self) -> Option<()> {
        let old = self.bounds;
        for i in 0..self.width {
            let row = &self.matrix[i][..=self.width];
            let lo = dot(row, |j| if row[j] < 0 { old[j].1 } else { old[j].0 })?;
            let hi = dot(row, |j| if row[j] < 0 { old[j].0 } else { old[j].1 })?;
            self.bounds[i] = (old[i].0.min(lo), old[i].1.max(hi));
        }
        Some(())
    }
}

impl Action for Checked {
    type State = Row;

    fn apply(&mut self, x: &mut Row) -> Option<()> {
        let old = *x;
        for (dest, row) in x[..self.width].iter_mut().zip(&self.matrix) {
            *dest = dot(&row[..=self.width], |j| old[j])?;
        }
        Some(())
    }

    fn square(&mut self) -> Option<()> {
        self.extend_bounds()?;
        let old = self.matrix;
        for i in 0..self.width {
            for j in 0..=self.width {
                self.matrix[i][j] = dot(&old[i][..=self.width], |k| old[k][j])?;
            }
        }
        Some(())
    }
}

struct Wide {
    d: usize,
    matrix: Vec<BigInt>,
    growing: bool,
}

impl Wide {
    // A huge eigenvalue can be irrelevant to these arguments. Before
    // the first expensive square, require evidence that the actual
    // orbit also needs more than a machine word.
    fn needs_check(&self) -> bool {
        !self.growing && self.matrix.iter().any(|c| c.bits() > 1024)
    }

    fn check_growth(&mut self, next: &[BigInt]) -> Option<()> {
        if next.iter().all(|v| v.bits() <= 64) {
            return None;
        }
        self.growing = true;
        Some(())
    }
}

impl Action for Wide {
    type State = Vec<BigInt>;

    fn apply(&mut self, x: &mut Self::State) -> Option<()> {
        let next = product(&self.matrix, x, self.d, 1)?;
        if self.needs_check() {
            self.check_growth(&next)?;
        }
        *x = next;
        Some(())
    }

    fn skip(&mut self, x: &Self::State) -> Option<()> {
        if self.needs_check() {
            self.check_growth(&product(&self.matrix, x, self.d, 1)?)?;
        }
        Some(())
    }

    fn square(&mut self) -> Option<()> {
        self.matrix = product(&self.matrix, &self.matrix, self.d, self.d)?;
        Some(())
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
                            if let Some(small) = code.orbit(&seed, n) {
                                assert!(fits);
                                assert_eq!(x, BigInt::from(small[0]));
                                assert_eq!(y, BigInt::from(small[1]));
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
    fn exponential_coefficients_can_have_a_short_period_on_the_actual_inputs() {
        let mut code = Series::default();
        let delta = code.push(Sub, Slot(1), Slot(2)).unwrap();
        let scaled = code.push(Mul, Literal(1_000_000_000), delta).unwrap();
        let a = code.push(Sub, scaled, Slot(1)).unwrap();
        let b = code.push(Sub, Literal(0), Slot(2)).unwrap();
        let n = code.push(Sub, Slot(0), Literal(1)).unwrap();
        let code = code.finish(&[n, a, b]);
        for count in [256, 257, 32780, 1_000_001] {
            let seed = [count as i64, 1, 1];
            assert!(
                code.checked_power(&code.matrix(3).unwrap(), &seed, count)
                    .is_none()
            );
            let sign = if count % 2 == 0 { 1 } else { -1 };
            assert_eq!(code.run(&seed, count).unwrap()[..3], [0, sign, sign]);
        }
    }

    #[test]
    fn a_late_overflow_can_hide_in_the_last_period_or_the_remainder() {
        let mut code = Series::default();
        let plus = code.push(Add, Slot(1), Literal(2)).unwrap();
        let x = code.push(Sub, plus, Literal(1)).unwrap();
        let code = code.finish(&[x, Slot(0)]);
        let top = i64::MAX;
        assert!(code.orbit(&[top - 256, top - 256], 512).is_none());
        assert!(code.orbit(&[top - 257, top - 257], 513).is_none());
        let ok = code.orbit(&[top - 257, top - 257], 512).unwrap();
        assert_eq!(ok[..2], [top - 1, top - 1]);
    }

    #[test]
    fn the_final_partial_block_checks_even_dead_operations() {
        let mut code = Series::default();
        code.push(Add, Slot(0), Literal(2)).unwrap();
        let next = code.push(Add, Slot(0), Literal(1)).unwrap();
        let code = code.finish(&[next]);
        let base = code.matrix(1).unwrap();
        let seed = [i64::MAX - 257];
        assert_eq!(
            code.checked_power(&base, &seed, 256).unwrap()[0],
            i64::MAX - 1
        );
        assert!(code.checked_power(&base, &seed, 257).is_none());
    }

    #[test]
    fn a_skipped_bit_probes_growth_before_squaring() {
        let mut m = Wide {
            d: 1,
            matrix: vec![BigInt::one() << 1025usize],
            growing: false,
        };
        let mut x = vec![BigInt::zero()];
        assert!(m.repeat(&mut x, 2).is_none());
        assert_eq!(m.matrix[0].bits(), 1026);
        x[0] = BigInt::one();
        m.repeat(&mut x, 2).unwrap();
        assert_eq!(x, [BigInt::one() << 2050usize]);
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
