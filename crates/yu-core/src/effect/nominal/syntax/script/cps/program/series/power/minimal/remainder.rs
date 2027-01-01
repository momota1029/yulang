//! X^n in Z[X]/(X^d - sum(c_i X^i)), consuming high bits first.
use super::{BITS, BigInt, ORDER, One, Zero, add_scaled, exact};

type Poly = [BigInt; ORDER];

pub(super) fn power(c: &[i64], n: usize) -> Option<Poly> {
    debug_assert!(n > 0 && (1..=ORDER).contains(&c.len()));
    if let &[base] = c
        && base.unsigned_abs().is_power_of_two()
    {
        let shift = (base.trailing_zeros() as usize).checked_mul(n)?;
        if shift as u64 >= BITS {
            return None;
        }
        let v = BigInt::one() << shift;
        let v = if base < 0 && n & 1 != 0 { -v } else { v };
        return Some([v, BigInt::ZERO, BigInt::ZERO]);
    }
    if let &[s, t] = c
        && matches!(s, -1 | 1)
        && t != 0
    {
        return quadratic(s, t, n);
    }
    let mut r = [BigInt::ZERO; ORDER];
    r[0] = BigInt::one();
    let d = c.len();
    for bit in (0..=n.ilog2()).rev() {
        // For a set bit multiply by X before reducing the square.
        let extra = (n >> bit) & 1;
        let mut wide = [BigInt::ZERO; 2 * ORDER];
        for i in 0..d {
            if r[i].is_zero() {
                continue;
            }
            for j in 0..=i {
                if r[j].is_zero() {
                    continue;
                }
                let z = mul(&r[i], &r[j])?;
                add_scaled(&mut wide[i + j + extra], &z, if i == j { 1 } else { 2 })?;
            }
        }
        for k in (d..2 * d).rev() {
            let v = std::mem::take(&mut wide[k]);
            for (dst, &a) in wide[k - d..k].iter_mut().zip(c) {
                add_scaled(dst, &v, i128::from(a))?;
            }
        }
        for i in 0..d {
            r[i] = std::mem::take(&mut wide[i]);
        }
    }
    Some(r)
}

// X^k = u X + v has norm v² + t u v - s u² = (-s)^k.
// For s = ±1 this eliminates the mixed product with one exact small
// division. The odd step multiplies by X and reduces X² = t X + s.
fn quadratic(s: i64, t: i64, n: usize) -> Option<Poly> {
    let (s, t) = (i128::from(s), i128::from(t));
    let (mut u, mut v) = (BigInt::one(), BigInt::ZERO);
    let mut norm = -s;
    for bit in (0..n.ilog2()).rev() {
        let uu = mul(&u, &u)?;
        let vv = mul(&v, &v)?;
        let mut cross = BigInt::from(norm) - &vv;
        add_scaled(&mut cross, &uu, s)?;
        let mut a = exact(cross, t)? << 1usize;
        add_scaled(&mut a, &uu, t)?;
        let mut b = vv;
        add_scaled(&mut b, &uu, s)?;
        if (n >> bit) & 1 == 0 {
            (u, v, norm) = (a, b, 1);
        } else {
            add_scaled(&mut b, &a, t)?;
            (u, v, norm) = (b, if s == 1 { a } else { -a }, -s);
        }
    }
    Some([v, u, BigInt::ZERO])
}

fn mul(a: &BigInt, b: &BigInt) -> Option<BigInt> {
    if a.bits() + b.bits() > BITS + 1 {
        return None;
    }
    let value = a * b;
    (value.bits() <= BITS).then_some(value)
}
