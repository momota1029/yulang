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
        if subtract && b == 2 {
            return BigInt::from(periodic(n, initial(0), initial(1)));
        }
        return quadratic(n, subtract, initial);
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

// For X² = X - 1 the coefficients repeat every six shifts. Use a
// wider difference so the exact path also works at signed limits.
pub(super) fn periodic(n: usize, x: i64, y: i64) -> i128 {
    let (x, y) = (i128::from(x), i128::from(y));
    match n % 6 {
        0 => x,
        1 => y,
        2 => y - x,
        3 => -x,
        4 => -y,
        _ => x - y,
    }
}

// Coefficients of X in X^k modulo X² = X + 1. These are independent
// of the two initial values. Entry 93 is the last one fitting u64.
static COEFFICIENT: [u64; 94] = {
    let mut t = [0; 94];
    t[1] = 1;
    let mut k = 2;
    while k < t.len() {
        t[k] = t[k - 1] + t[k - 2];
        k += 1;
    }
    t
};

// For X² = -X + 1, changing X to -X gives the positive recurrence.
// Account for this sign only when applying the two coefficients.
fn quadratic(n: usize, negative: bool, initial: impl Fn(usize) -> i64) -> BigInt {
    let mut bits = n.ilog2().saturating_sub(6);
    if n >> bits >= COEFFICIENT.len() {
        bits += 1;
    }
    let k = n >> bits;
    let mut u = BigInt::from(COEFFICIENT[k]);
    let mut v = BigInt::from(COEFFICIENT[k - 1]);
    // X^k = u*X + v has norm v² + u*v - u² = (-1)^k. Each
    // additional bit needs only two squares, no mixed product.
    let mut norm = if k & 1 == 0 { 1i32 } else { -1 };
    for bit in (0..bits).rev() {
        let a = &u * &u;
        let b = &v * &v;
        let mut cross = &a - &b;
        cross += norm;
        let first = (cross << 1usize) + &a;
        let second = b + a;
        if (n >> bit) & 1 == 0 {
            (u, v, norm) = (first, second, 1);
        } else {
            (u, v, norm) = (&first + second, first, -1);
        }
    }
    let x = u * initial(1);
    let y = v * initial(0);
    if !negative {
        x + y
    } else if n & 1 == 0 {
        y - x
    } else {
        x - y
    }
}
