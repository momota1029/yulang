//! Two nested row maps, or a single map with a bound vector.
//! Keep all speculative results private until every dot is finite.
use super::*;
use crate::recursive::branch::dense;
use std::num::NonZeroUsize;

impl<const TRACE: bool> Machine<'_, TRACE> {
    pub(in super::super) fn map_dots(&mut self, id: u32, up: &[V], seq: Src) -> Option<V> {
        let mut analysis = Analysis::new(self);
        let (result, steps) = match up {
            [V::Dense(fixed)] => {
                let Fact::Dot = analysis.call(id, Up::Fixed, smallvec![Fact::Row], 0)? else {
                    return None;
                };
                fixed.dot_rows(&self.read(seq).ok()?)?
            }
            [right] => {
                let (k, b) = right.real_rows()?;
                let left = self.read(seq).ok()?;
                let (width, a) = left.real_rows()?;
                let (m, n) = (a.len() / width, b.len() / k);
                if k != width
                    || m < 4
                    || n < 8
                    || k < 8
                    || b.len() > lanes::MAX_CELLS
                    || m.checked_mul(n)? > lanes::MAX_CELLS
                {
                    return None;
                }
                let Fact::Products = analysis.call(id, Up::Rows(n), smallvec![Fact::Row], 0)?
                else {
                    return None;
                };
                (multiply(a, b, k, m, n)?, m)
            }
            _ => return None,
        };
        if TRACE {
            let (calls, tails, primitives, maps) = (
                analysis.calls,
                analysis.tails,
                analysis.primitives,
                analysis.inner,
            );
            self.report.calls += (calls + primitives) * steps;
            self.report.primitives += primitives * steps;
            self.report.tails += tails * steps;
            self.report.mapped += (1 + maps) * steps;
            self.report.grouped_steps += (1 + maps) * steps;
        }
        Some(result)
    }
}

fn multiply(a: &[i64], b: &[i64], k: usize, m: usize, n: usize) -> Option<V> {
    let a = value::dense::float_slice(a)?;
    let b = value::dense::float_slice(b)?;
    let mut result = Vec::new();
    result.try_reserve_exact(m * n).ok()?;
    result.resize(m * n, 0.0);
    // A single speculative group may perform at most 4 * MAX_CELLS
    // multiply/add pairs. Keep the ordinary grouped path above that.
    let rows = 4 * (lanes::MAX_CELLS / b.len());
    if m <= rows && std::ptr::eq(a, b) && dense::lower_gram(&mut result, a, k, n) {
        // Swapping the factors preserves each finite product, including
        // signed zero. The addition order is identical for both dots.
        for i in 0..n {
            for j in 0..=i {
                let value = result[i * n + j];
                if !value.is_finite() {
                    return None;
                }
                result[j * n + i] = value;
            }
        }
    } else {
        let mut right = Vec::new();
        right.try_reserve_exact(b.len()).ok()?;
        for j in 0..k {
            right.extend(b[j..].iter().step_by(k).copied());
        }
        for (dst, src) in result.chunks_mut(rows * n).zip(a.chunks(rows * k)) {
            dense::product(dst, src, &right, k, n);
            if !dst.iter().all(|v| v.is_finite()) {
                return None;
            }
        }
    }
    let words = result.into_iter().map(|v| v.to_bits() as i64).collect();
    Some(V::packed(Base::Float, words, Some(NonZeroUsize::new(n)?)))
}
