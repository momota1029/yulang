//! A pair of checked progressions represents the complete, immutable
//! result of a strict map. No code, capture or handler survives here.
use super::*;
use std::cell::OnceCell;
use std::ops::Range;

#[derive(Clone, Copy)]
pub(in super::super::super) struct Progression {
    pub first: i64,
    pub step: i64,
    pub division: Option<(real::IntegerDivision, i64)>,
}

pub(super) struct Series {
    fields: [Progression; 2],
    len: usize,
    // Only consumers requiring a contiguous slice (tree building or a
    // compiled loop) pay for expansion. All aliases see the same rows.
    dense: OnceCell<Vec<[i64; 2]>>,
}

#[derive(Clone, Copy)]
pub(in super::super::super) struct Window<'a> {
    source: &'a Series,
    start: usize,
    len: usize,
}

impl V {
    // For consumers that may demand a slice of contiguous memory. Never
    // expand more than twice the visible span for a short tail or prefix.
    pub(in super::super::super) fn pair_owner(&self) -> Option<(Self, usize)> {
        let rows = self.pair_rows()?;
        let len = rows.len();
        if let PairRows::Series(w) = rows
            && len < w.source.len - len
            && w.source.dense.get().is_none()
        {
            return Some((Self::pair_series(w.fields(), len), len));
        }
        Some((self.clone(), len))
    }

    // The producer checked every intermediate, including discarded
    // expressions. Only the first values and strides need to survive.
    pub(in super::super::super) fn pair_series(fields: [Progression; 2], len: usize) -> Self {
        let series = Series {
            fields,
            len,
            dense: OnceCell::new(),
        };
        Self::List(
            0,
            Rc::new(Sequence::Packed(Packed {
                base: Base::Int,
                storage: Storage::Series(Rc::new(series)),
            })),
        )
    }
}

#[derive(Clone, Copy)]
pub(in super::super::super) enum PairRows<'a> {
    Dense(&'a [[i64; 2]]),
    Series(Window<'a>),
}

impl<'a> PairRows<'a> {
    pub(in super::super::super) fn len(self) -> usize {
        match self {
            Self::Dense(rows) => rows.len(),
            Self::Series(w) => w.len,
        }
    }

    pub(in super::super::super) fn slice(self, range: Range<usize>) -> Option<Self> {
        match self {
            Self::Dense(rows) => Some(Self::Dense(rows.get(range)?)),
            Self::Series(w) => Some(Self::Series(w.slice(range)?)),
        }
    }

    #[inline]
    pub(in super::super::super) fn get(self, i: usize) -> Option<[i64; 2]> {
        match self {
            Self::Dense(rows) => rows.get(i).copied(),
            Self::Series(w) => w.get(i),
        }
    }

    pub(in super::super::super) fn contiguous(self) -> Option<&'a [[i64; 2]]> {
        match self {
            Self::Dense(rows) => Some(rows),
            Self::Series(w) => w.contiguous(),
        }
    }
}

impl Series {
    pub(super) fn window(&self, bounds: Range<usize>) -> Option<Window<'_>> {
        (bounds.end <= self.len).then_some(Window {
            source: self,
            start: bounds.start,
            len: bounds.end.checked_sub(bounds.start)?,
        })
    }

    pub(super) fn len(&self) -> usize {
        self.len
    }

    #[inline]
    pub(super) fn at(&self, i: usize) -> [i64; 2] {
        debug_assert!(i < self.len);
        self.fields.map(|field| field.at(i))
    }
}

impl<'a> Window<'a> {
    // Move the numerator, never the divided value, to the visible origin.
    pub(in super::super::super) fn fields(self) -> [Progression; 2] {
        self.source.fields.map(|f| Progression {
            first: f.numerator(self.start),
            ..f
        })
    }

    pub(in super::super::super) fn slice(self, bounds: Range<usize>) -> Option<Self> {
        if bounds.end > self.len || bounds.start > bounds.end {
            return None;
        }
        self.source
            .window(self.start + bounds.start..self.start + bounds.end)
    }

    #[inline]
    pub(in super::super::super) fn get(self, i: usize) -> Option<[i64; 2]> {
        (i < self.len).then(|| self.source.at(self.start + i))
    }

    #[inline]
    pub(in super::super::super) fn iter(self) -> impl ExactSizeIterator<Item = [i64; 2]> + 'a {
        (self.start..self.start + self.len).map(move |i| self.source.at(i))
    }

    pub(in super::super::super) fn contiguous(self) -> Option<&'a [[i64; 2]]> {
        let data = self.source;
        if data.dense.get().is_none() {
            let mut rows = Vec::new();
            rows.try_reserve_exact(data.len).ok()?;
            rows.extend(data.window(0..data.len)?.iter());
            data.dense.set(rows).ok()?;
        }
        data.dense.get()?.get(self.start..self.start + self.len)
    }
}

impl Progression {
    #[inline]
    fn numerator(self, i: usize) -> i64 {
        // Differences can exceed i64. Both endpoints fit, so computing
        // the multiply-add modulo 2^64 gives the exact signed result.
        self.first.wrapping_add(self.step.wrapping_mul(i as i64))
    }

    #[inline]
    fn at(self, i: usize) -> i64 {
        let n = self.numerator(i);
        match self.division {
            None => n,
            Some((op, d)) => op.checked(n, d).expect("checked progression endpoints"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use real::IntegerDivision::{Quotient, Remainder};

    #[test]
    fn slices_share_checked_values_but_small_windows_expand_only_visible_rows() -> Run<()> {
        let fields = [Quotient, Remainder].map(|op| Progression {
            first: 397,
            step: -7,
            division: Some((op, -9)),
        });
        let source = V::pair_series(fields, 128);
        let expected: Vec<_> = (0..128)
            .map(|i| {
                let x = 397 - 7 * i;
                [x / -9, x % -9]
            })
            .collect();
        let outer = source.project(&Projection::Rest(7, 17))?;
        let inner = outer.project(&Projection::Rest(45, 43))?;
        let PairRows::Series(root) = source.pair_rows().unwrap() else {
            panic!()
        };
        for (v, range) in [(&inner, 52..68), (&outer, 7..111), (&source, 0..128)] {
            let (owner, n) = v.pair_owner().unwrap();
            let PairRows::Series(w) = owner.pair_rows().unwrap() else {
                panic!()
            };
            assert_eq!(n, range.len());
            assert_eq!(w.get(n), None);
            assert!(w.slice(0..n + 1).is_none());
            assert_eq!(w.slice(n..n).unwrap().iter().count(), 0);
            assert!(w.iter().eq(expected[range.clone()].iter().copied()));
            assert_eq!(w.contiguous().unwrap(), &expected[range]);
            assert!(w.source.len <= 2 * n);
            assert_eq!(root.source.dense.get().is_some(), n >= 64);
        }
        assert_eq!(inner.integer_pairs().unwrap(), &expected[52..68]);
        Ok(())
    }
}
