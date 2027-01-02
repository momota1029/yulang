//! A finite bound and the first item share a representation. The first
//! item already includes any adjustment for an excluded open bound.
use super::*;
use std::borrow::Cow;

pub(in super::super) enum Interval {
    Small(Bounds<i64>),
    Wide(Bounds<BigInt>),
}

#[derive(Clone)]
pub(in super::super) struct Bounds<T> {
    pub first: T,
    pub end: Option<T>,
    pub inclusive: bool,
    pub exclude: bool,
}

impl<T> Bounds<T> {
    fn bounded(first: T, end: T, inclusive: bool) -> Self {
        Self {
            first,
            end: Some(end),
            inclusive,
            exclude: false,
        }
    }

    fn open(first: T, exclude: bool) -> Self {
        Self {
            first,
            end: None,
            inclusive: true,
            exclude,
        }
    }
}

impl Bounds<i64> {
    // Both the difference and an inclusive upper limit fit in i128,
    // even across the full machine range. Keep a reversed range signed.
    pub(in super::super) fn count(&self) -> Option<i128> {
        Some(i128::from(self.end?) - i128::from(self.first) + i128::from(self.inclusive))
    }
}

impl V {
    pub(in super::super) fn range(&self, limit: &V, inclusive: bool) -> Run<V> {
        let span = match (self, limit) {
            (V::Small(first), V::Small(end)) => {
                Interval::Small(Bounds::bounded(*first, *end, inclusive))
            }
            _ => Interval::Wide(Bounds::bounded(
                self.integer()?,
                limit.integer()?,
                inclusive,
            )),
        };
        Ok(V::Range(Rc::new(span)))
    }

    pub(in super::super) fn open_range(&self, exclude: bool) -> Run<V> {
        let span = if let V::Small(n) = self
            && let Some(first) = n.checked_add(i64::from(exclude))
        {
            Interval::Small(Bounds::open(first, exclude))
        } else {
            // Excluding the predecessor of i64::MIN enters the word range.
            let first = self.integer()? + usize::from(exclude);
            match i64::try_from(&first) {
                Ok(n) => Interval::Small(Bounds::open(n, exclude)),
                Err(_) => Interval::Wide(Bounds::open(first, exclude)),
            }
        };
        Ok(V::Range(Rc::new(span)))
    }
}

impl Interval {
    /// §3.2. Convert to a half-open interval before narrowing to machine
    /// offsets. A negative endpoint and a huge positive one clip differently.
    pub(super) fn clipped_bounds(&self, len: usize) -> (usize, usize) {
        let bounds = self.exact();
        let clip = |n: &BigInt| {
            if n < &BigInt::from(0) {
                0
            } else {
                usize::try_from(n).unwrap_or(len).min(len)
            }
        };
        let start = clip(&bounds.first);
        let end = bounds
            .end
            .as_ref()
            .map_or(len, |n| clip(&(n + usize::from(bounds.inclusive))));
        (start, end.max(start))
    }

    pub(super) fn sequence(&self) -> Run<Sequence> {
        let (first, len) = match self {
            Self::Small(b) => {
                let n = b.count().ok_or(Invalid)?.max(0);
                (b.first.into(), usize::try_from(n).map_err(|_| Invalid)?)
            }
            Self::Wide(b) => {
                let end = b.end.as_ref().ok_or(Invalid)?;
                let n = (end - &b.first + usize::from(b.inclusive)).max(0.into());
                (b.first.clone(), usize::try_from(n).map_err(|_| Invalid)?)
            }
        };
        Ok(Sequence::Range { first, len })
    }

    pub(super) fn exact(&self) -> Cow<'_, Bounds<BigInt>> {
        match self {
            Self::Small(b) => Cow::Owned(Bounds {
                first: b.first.into(),
                end: b.end.map(BigInt::from),
                inclusive: b.inclusive,
                exclude: b.exclude,
            }),
            Self::Wide(b) => Cow::Borrowed(b),
        }
    }

    pub(super) fn step(&self, i: usize) -> Option<V> {
        match self {
            Self::Wide(b) => b.step(i),
            Self::Small(b) => {
                if let Ok(delta) = i64::try_from(i)
                    && let Some(x) = b.first.checked_add(delta)
                {
                    return b
                        .end
                        .is_none_or(|end| x < end || b.inclusive && x == end)
                        .then_some(V::Small(x));
                }
                // An open interval may cross i64::MAX. A large offset can
                // also land in range when the first item is negative.
                self.exact().step(i)
            }
        }
    }
}

impl Bounds<BigInt> {
    fn step(&self, i: usize) -> Option<V> {
        let x = &self.first + i;
        if let Some(end) = &self.end
            && (x > *end || !self.inclusive && x == *end)
        {
            return None;
        }
        Some(V::pack(Value::Num(x)))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn open_ranges_choose_storage_after_the_exclusion() {
        let below = V::pack(Value::Num(BigInt::from(i64::MIN) - 1));
        let V::Range(span) = below.open_range(true).unwrap() else {
            panic!()
        };
        assert!(matches!(&*span, Interval::Small(b) if b.first == i64::MIN));
        assert!(matches!(span.step(1), Some(V::Small(n)) if n == i64::MIN + 1));
        let V::Range(span) = V::Small(i64::MAX).open_range(true).unwrap() else {
            panic!()
        };
        assert_eq!(
            span.step(0).unwrap().integer().unwrap(),
            BigInt::from(i64::MAX) + 1
        );
    }

    #[cfg(target_pointer_width = "64")]
    #[test]
    fn the_last_offset_can_fit_even_when_the_length_does_not() {
        let V::Range(span) = V::Small(i64::MIN).range(&V::Small(i64::MAX), true).unwrap() else {
            panic!()
        };
        assert!(span.sequence().is_err());
        assert!(matches!(span.step(usize::MAX), Some(V::Small(i64::MAX))));
    }
}
