//! Apply a checked local reply to the exact input slice. Only contiguous
//! sums use the closed form. Preserve order for lists and non-additive folds.
use super::*;

pub(super) struct Items<'a> {
    pub xs: &'a Source<'a>,
    pub offset: usize,
    pub len: usize,
    pub fold: Option<&'a Fold>,
    pub acc: Word,
}

impl Items<'_> {
    pub fn bounds(&self) -> Option<(i64, i64)> {
        if let Source::Range(start) = self.xs {
            let lo = start.checked_add(i64::try_from(self.offset).ok()?)?;
            let hi = lo.checked_add(i64::try_from(self.len.checked_sub(1)?).ok()?)?;
            return Some((lo, hi));
        }
        let (mut lo, mut hi) = (i64::MAX, i64::MIN);
        visit(self.xs, self.offset, self.len, |x| {
            lo = lo.min(x);
            hi = hi.max(x);
            Some(())
        })?;
        (lo <= hi).then_some((lo, hi))
    }

    pub fn apply(&self, cut: Option<i64>, reply: impl Fn(i64) -> Option<i64>) -> Option<V> {
        let Some(fold) = self.fold else {
            let mut out = Vec::new();
            out.try_reserve_exact(self.len).ok()?;
            visit(self.xs, self.offset, self.len, |x| {
                out.push(reply(x)?);
                Some(())
            })?;
            return Some(V::packed(Base::Int, out, None));
        };
        if matches!(self.xs, Source::Range(_))
            && !fold.reverse
            && matches!(fold.op, Arithmetic::Add | Arithmetic::Sub)
            && let Word::Int(seed) = self.acc
        {
            let mut sum = series::RangeSum {
                first: self.bounds()?.0,
                len: self.len,
                seed,
                subtract: fold.op == Arithmetic::Sub,
            };
            if let Some(cut) = cut {
                let left = usize::try_from(cut.checked_sub(sum.first)?).ok()?;
                let right = sum.len.checked_sub(left)?;
                sum.len = left;
                sum = series::RangeSum {
                    seed: sum.checked(&reply)?,
                    first: cut,
                    len: right,
                    subtract: fold.op == Arithmetic::Sub,
                };
            }
            return sum.checked(reply).map(V::Small);
        }
        fold.apply(
            &mut Answers::new(reply),
            self.xs,
            self.offset,
            self.len,
            self.acc,
        )
    }
}
