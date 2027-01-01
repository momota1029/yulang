//! Smallest monic relation on the *actual* second differences. These
//! follow the linear part of the update even when a row reads the counter.
use super::{BITS, BigInt, Matrix};
use num_integer::Integer;
use num_traits::{One, Zero};
mod remainder;
#[cfg(test)]
mod tests;

const WIDTH: usize = 4;
const ORDER: usize = WIDTH - 1;
type State = [i128; WIDTH];

/// x[d+i] - sum(c[j] * x[i+j]) is affine in i. Keep both coefficients
/// so that reducing differences never loses the counter or translations.
pub(super) struct Reduction {
    degree: usize,
    c: [i64; ORDER],
    seeds: [State; ORDER],
    offset: State,
    slope: State,
    linear: [bool; WIDTH],
    ratios: Option<[i64; WIDTH]>,
    q: i128,
    derivative: i128,
    width: usize,
}

impl Reduction {
    pub(super) fn find(m: &Matrix, initial: &[i64]) -> Option<Self> {
        let w = initial.len();
        let mut x = [[0; WIDTH]; ORDER + 3];
        for (dst, &v) in x[0].iter_mut().zip(initial) {
            *dst = i128::from(v);
        }
        x[1] = step(m, &x[0], w)?;
        let mut y = [[0; WIDTH]; ORDER + 1];
        let mut basis = [Column::default(); ORDER];
        for d in 0..=ORDER {
            x[d + 2] = step(m, &x[d + 1], w)?;
            for i in 0..w {
                let first = x[d + 1][i].checked_sub(x[d][i])?;
                y[d][i] = x[d + 2][i].checked_sub(x[d + 1][i])?.checked_sub(first)?;
            }
            let mut col = Column {
                vector: y[d],
                ..Column::default()
            };
            col.weights[d] = 1;
            for prior in &basis[..d] {
                col.eliminate(prior)?;
            }
            if let Some(pivot) = col.vector.iter().position(|&v| v != 0) {
                col.pivot = pivot;
                *basis.get_mut(d)? = col;
                continue;
            }
            if d == 0 {
                return None;
            }
            let mut c = [0; ORDER];
            let mut q = 1i128;
            let mut derivative = d as i128;
            for (i, t) in c[..d].iter_mut().enumerate() {
                let a = col.weights[i].checked_neg()?;
                let b = col.weights[d];
                if a.checked_rem(b)? != 0 {
                    return None;
                }
                *t = i64::try_from(a.checked_div(b)?).ok()?;
                q -= i128::from(*t);
                derivative -= i as i128 * i128::from(*t);
            }
            let coeff = &c[..d];
            // Check the original, uneliminated columns, including zeros.
            if residual(&y, coeff)? != [0; WIDTH] {
                return None;
            }
            // Splitting is useful only when a shared polynomial would
            // mix different rates of growth. Keep a single shared power
            // for order one (except for the singular root).
            let ratios = if d > 1 || q == 0 {
                geometric(&y[..=d], w)
            } else {
                None
            };
            if q == 0 && ratios.is_none() {
                return None;
            }
            let offset = residual(&x, coeff)?;
            let mut slope = residual(&x[1..], coeff)?;
            for i in 0..w {
                slope[i] = slope[i].checked_sub(offset[i])?;
            }
            let linear = std::array::from_fn(|i| y[..d].iter().all(|v| v[i] == 0));
            return Some(Self {
                degree: d,
                c,
                seeds: x[..ORDER].try_into().ok()?,
                offset,
                slope,
                linear,
                ratios,
                q,
                derivative,
                width: w,
            });
        }
        None
    }

    pub(super) fn evaluate(&self, n: usize) -> Option<Vec<BigInt>> {
        if let Some(ratios) = self.ratios {
            return (0..self.width)
                .map(|i| scalar(self.seeds.map(|x| x[i]), ratios[i], n))
                .collect();
        }
        let r = remainder::power(&self.c[..self.degree], n)?;
        let mut correction = None;
        let mut out = Vec::with_capacity(self.width);
        for i in 0..self.width {
            // A coordinate zero on the entire difference basis stays
            // zero on all later differences, including the loop counter.
            if self.linear[i] {
                let x = BigInt::from(self.seeds[0][i]);
                out.push((BigInt::from(self.seeds[1][i]) - &x) * n + x);
                continue;
            }
            let mut sum = BigInt::ZERO;
            for (a, seed) in r.iter().zip(self.seeds) {
                add_scaled(&mut sum, a, seed[i])?;
            }
            if self.offset[i] != 0 || self.slope[i] != 0 {
                if correction.is_none() {
                    correction = Some(self.correct(&r, n)?);
                }
                let (a, b) = correction.as_ref()?;
                add_scaled(&mut sum, a, self.offset[i])?;
                add_scaled(&mut sum, b, self.slope[i])?;
            }
            out.push(sum);
        }
        Some(out)
    }

    // X^n - R = Q H. Recover H(1) and H'(1) by value and derivative.
    // Higher powers of (X-1) annihilate the affine residual Q(E)x.
    fn correct(&self, r: &[BigInt], n: usize) -> Option<(BigInt, BigInt)> {
        let mut value = BigInt::one();
        let mut slope = BigInt::from(n);
        for (i, a) in r.iter().enumerate() {
            add_scaled(&mut value, a, -1)?;
            add_scaled(&mut slope, a, -(i as i128))?;
        }
        let a = exact(value, self.q)?;
        add_scaled(&mut slope, &a, -self.derivative)?;
        Some((a, exact(slope, self.q)?))
    }
}

// The error y[k+1] - r*y[k] obeys the same order-d recurrence as y.
// Checking all d initial errors proves that the whole coordinate splits.
fn geometric(y: &[State], w: usize) -> Option<[i64; WIDTH]> {
    let mut ratios = [0; WIDTH];
    for (i, dst) in ratios[..w].iter_mut().enumerate() {
        if y[0][i] != 0 {
            *dst = i64::try_from(y[1][i].checked_div(y[0][i])?).ok()?;
        }
        for pair in y.windows(2) {
            if pair[0][i].checked_mul(i128::from(*dst))? != pair[1][i] {
                return None;
            }
        }
    }
    Some(ratios)
}

// Sum a geometric second difference twice, including the unit root.
fn scalar([x, next, third]: [i128; 3], r: i64, count: usize) -> Option<BigInt> {
    let n = count as i128;
    let delta = next.checked_sub(x)?;
    let second = third.checked_sub(next)?.checked_sub(delta)?;
    let mut result = BigInt::from(x) + BigInt::from(delta) * count;
    if second != 0 {
        let h = if r == 1 {
            BigInt::from(n * (n - 1) / 2)
        } else {
            let t = i128::from(r) - 1;
            let [power, ..] = remainder::power(&[r], count)?;
            exact(power - (1 + n * t), t * t)?
        };
        add_scaled(&mut result, &h, second)?;
    }
    Some(result)
}

fn step(m: &Matrix, x: &State, w: usize) -> Option<State> {
    let mut out = [0; WIDTH];
    for i in 0..w {
        let mut total = i128::from(m[i][w]);
        for (&v, &a) in x[..w].iter().zip(&m[i]) {
            total = total.checked_add(v.checked_mul(i128::from(a))?)?;
        }
        out[i] = total;
    }
    Some(out)
}

fn residual(x: &[State], c: &[i64]) -> Option<State> {
    let mut out = x[c.len()];
    for (&a, row) in c.iter().zip(x) {
        for (dst, &v) in out.iter_mut().zip(row) {
            *dst = dst.checked_sub(v.checked_mul(i128::from(a))?)?;
        }
    }
    Some(out)
}

// Every column carries its combination of the original basis vectors.
// Nonzero pivots preserve independence until the first zero column.
#[derive(Default, Copy, Clone)]
struct Column {
    vector: State,
    weights: [i128; ORDER + 1],
    pivot: usize,
}

impl Column {
    fn eliminate(&mut self, prior: &Self) -> Option<()> {
        let i = prior.pivot;
        if self.vector[i] == 0 {
            return Some(());
        }
        let a = prior.vector[i];
        let b = self.vector[i];
        // A common scale in the input should not be squared at every
        // pivot. Divide both multipliers, including those for weights.
        let common = i128::try_from(a.unsigned_abs().gcd(&b.unsigned_abs())).ok()?;
        let (a, b) = (a / common, b / common);
        let dst = self.vector.iter_mut().chain(&mut self.weights);
        let src = prior.vector.iter().chain(&prior.weights);
        for (v, &u) in dst.zip(src) {
            *v = v.checked_mul(a)?.checked_sub(u.checked_mul(b)?)?;
        }
        Some(())
    }
}

fn exact(value: BigInt, divisor: i128) -> Option<BigInt> {
    match divisor {
        0 => None,
        1 => Some(value),
        -1 => Some(-value),
        _ => {
            let (v, r) = value.div_rem(&BigInt::from(divisor));
            r.is_zero().then_some(v)
        }
    }
}

fn add_scaled(sum: &mut BigInt, x: &BigInt, c: i128) -> Option<()> {
    if c == 0 || x.is_zero() {
        return Some(());
    }
    let bits = i128::BITS - c.unsigned_abs().leading_zeros();
    if x.bits() + u64::from(bits) > BITS + 1 {
        return None;
    }
    match c {
        1 => *sum += x,
        -1 => *sum -= x,
        _ => *sum += x * c,
    }
    (sum.bits() <= BITS).then_some(())
}
