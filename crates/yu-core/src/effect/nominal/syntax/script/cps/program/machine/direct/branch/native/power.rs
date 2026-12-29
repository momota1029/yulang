//! Evaluate a two-lag integer recurrence by reducing powers of the
//! shift. The caller has checked the depth of the original calls.
use num_bigint::BigInt;

pub(super) const MAX_ORDER: usize = 8;

// The initial values are exactly the d leaves preceding the first
// internal point. For t >= d, s[t] = s[t-a] ± s[t-b]. Thus applying
// X^k to s at any offset is equivalent to applying X^(k-a) ± X^(k-b)
// there when k >= d. Reduce from the highest power downwards.
pub(super) fn at(
    a: usize,
    b: usize,
    subtract: bool,
    n: usize,
    initial: impl Fn(usize) -> i64,
) -> BigInt {
    let d = a.max(b);
    debug_assert!(a > 0 && b > 0 && d <= MAX_ORDER && n >= d);
    if d == 1 {
        return if subtract {
            BigInt::default()
        } else {
            BigInt::from(initial(0)) << n
        };
    }
    if d == 2 && a != b {
        return quadratic(n, subtract && b == 1, subtract && b == 2, initial);
    }
    let mut row: [BigInt; MAX_ORDER] = std::array::from_fn(|_| BigInt::default());
    row[0] = 1.into();
    for bit in (0..=n.ilog2()).rev() {
        // Extend the exponent prefix by one bit. The extra factor X
        // can be applied by starting the convolution one slot later.
        let extra = (n >> bit) & 1;
        let mut next: [BigInt; 2 * MAX_ORDER] = std::array::from_fn(|_| BigInt::default());
        for i in 0..d {
            next[extra + i + i] += &row[i] * &row[i];
            for j in 0..i {
                next[extra + i + j] += (&row[i] * &row[j]) << 1usize;
            }
        }
        for k in (d..2 * d).rev() {
            let high = std::mem::take(&mut next[k]);
            next[k - a] += &high;
            if subtract {
                next[k - b] -= high;
            } else {
                next[k - b] += high;
            }
        }
        for i in 0..d {
            row[i] = std::mem::take(&mut next[i]);
        }
    }
    (0..d).map(|i| &row[i] * initial(i)).sum()
}

// In the quadratic case X² = pX + q, with p and q both ±1. For a
// prefix X^k = uX + v the norm v² + p*u*v - q*u² is (-q)^k. Recover
// p*u*v from the norm to avoid the mixed product on each square.
fn quadratic(n: usize, neg_p: bool, neg_q: bool, initial: impl Fn(usize) -> i64) -> BigInt {
    let mut u = BigInt::from(0);
    let mut v = BigInt::from(1);
    let mut norm = 1i32;
    for bit in (0..=n.ilog2()).rev() {
        let a = &u * &u;
        let b = &v * &v;
        let mut cross = if neg_q { -(&a + &b) } else { &a - &b };
        cross += norm;
        let second = if neg_q { b - &a } else { b + &a };
        let first = a + (cross << 1usize);
        let odd = (n >> bit) & 1 != 0;
        norm = if odd && !neg_q { -1 } else { 1 };
        if odd {
            // (p*first*X + second)*X = (first + second)*X + q*p*first.
            u = &first + second;
            v = if neg_p == neg_q { first } else { -first };
        } else {
            u = if neg_p { -first } else { first };
            v = second;
        }
    }
    u * initial(1) + v * initial(0)
}
