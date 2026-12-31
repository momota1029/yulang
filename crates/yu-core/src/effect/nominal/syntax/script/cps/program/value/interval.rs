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
            Interval::Wide(Bounds::open(
                self.integer()? + usize::from(exclude),
                exclude,
            ))
        };
        Ok(V::Range(Rc::new(span)))
    }
}

impl Interval {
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
        if let Self::Small(b) = self
            && let Ok(delta) = i64::try_from(i)
            && let Some(x) = b.first.checked_add(delta)
        {
            return b
                .end
                .is_none_or(|end| x < end || b.inclusive && x == end)
                .then_some(V::Small(x));
        }
        // An open interval may cross i64::MAX. A large offset can also
        // land inside the word range when the first item is negative.
        let b = self.exact();
        let x = &b.first + i;
        if let Some(end) = &b.end
            && (x > *end || !b.inclusive && x == *end)
        {
            return None;
        }
        Some(V::pack(Value::Num(x)))
    }
}
