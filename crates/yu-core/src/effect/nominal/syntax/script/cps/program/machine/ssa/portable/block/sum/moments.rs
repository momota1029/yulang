//! Sum the six monomials 1, i, q, i², iq, q² for 0 ≤ i < n and
//! q = floor((a*i+b)/m). Control arithmetic is exact. Only the resulting
//! sums use the ring of 64-bit words.
use super::{Terms, Word};
use std::num::Wrapping;

pub(super) fn total(n: u64, line: Option<super::Quotient>, terms: Terms) -> Option<Word> {
    let [c, i, q, ii, iq, qq] = terms;
    if iq.0 == 0 && qq.0 == 0 {
        // No mixed or squared quotient survives in this word polynomial.
        // The same descent needs only the count of points under the line.
        let mut sum = c * Wrapping(n as i64) + i * pairs(n);
        if ii.0 != 0 {
            sum += ii * squares(n);
        }
        if q.0 != 0
            && let Some((a, b, m)) = line
        {
            sum += q * floor::<false>(n, a, b, m)?.0;
        }
        return Some(sum);
    }
    let sums = sums(n, line)?;
    Some(terms.into_iter().zip(sums).map(|(a, b)| a * b).sum())
}

pub(super) fn sums(n: u64, line: Option<super::Quotient>) -> Option<Terms> {
    let (s, t, u) = match line {
        Some((a, b, m)) => floor::<true>(n, a, b, m)?,
        None => (Wrapping(0), Wrapping(0), Wrapping(0)),
    };
    Some([Wrapping(n as i64), pairs(n), s, squares(n), t, u + u + s])
}

// Return Σq, Σi*q, Σbinom(q,2). The third quantity lets us exchange
// axes without ever dividing an already wrapped sum by two.
fn floor<const QUADRATIC: bool>(n: u64, a: u64, b: u64, m: u64) -> Option<(Word, Word, Word)> {
    let (d, e) = (a / m, b / m);
    let (a, b) = (a % m, b % m);
    let k = a.checked_mul(n - 1)?.checked_add(b)? / m;
    let count = Wrapping(n as i64);
    let indices = pairs(n);
    let (s, t, u) = if k == 0 {
        (Wrapping(0), Wrapping(0), Wrapping(0))
    } else {
        // The reduced line reaches height j+1 at p[j] = ceil(((j+1)m-b)/a).
        // Count the suffix p[j]..n, its index sum, and j times its length.
        // k > 0 implies 0 < a < m, so the divisor strictly decreases.
        let offset = (m - b).checked_add(a - 1)?;
        let (p, jp, pp) = floor::<QUADRATIC>(k, m, offset, a)?;
        let height = Wrapping(k as i64);
        (
            count * height - p,
            indices * height - pp,
            count * pairs(k) - jp,
        )
    };
    // Restore d*i + e. binom(d*i,2) = d²*binom(i,2) + i*binom(d,2).
    let (x, y) = (Wrapping(d as i64), Wrapping(e as i64));
    let first = s + x * indices + y * count;
    if !QUADRATIC {
        return Some((first, Wrapping(0), Wrapping(0)));
    }
    Some((
        first,
        t + x * squares(n) + y * indices,
        u + x * t + y * s + x * x * triples(n) + (pairs(d) + x * y) * indices + pairs(e) * count,
    ))
}

fn pairs(n: u64) -> Word {
    Wrapping((u128::from(n) * u128::from(n.saturating_sub(1)) / 2) as i64)
}

fn triples(n: u64) -> Word {
    // n is an iteration count, at most MAX_CELLS, and decreases on recursion.
    let n = u128::from(n);
    Wrapping((n * (n - 1) * n.saturating_sub(2) / 6) as i64)
}

fn squares(n: u64) -> Word {
    let t = triples(n);
    t + t + pairs(n)
}
