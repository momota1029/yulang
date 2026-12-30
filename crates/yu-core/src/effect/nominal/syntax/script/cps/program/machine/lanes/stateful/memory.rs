//! Bind distinct locations, never cached addresses. A range stays lazy
//! until its first successful store; snapshots continue to see the input.
use super::*;

pub(super) type Memory<'a> = SmallVec<[Column<'a>; MAX_ARRAYS]>;

pub(super) enum Column<'a> {
    Read(&'a [i64]),
    Write(&'a mut [i64]),
    Range {
        first: i64,
        len: usize,
        owner: Option<&'a mut V>,
    },
}

pub(super) fn kind(v: &V) -> Option<Kind> {
    match Source::from(v)?.0 {
        Source::Bits(_) => Some(Kind::Bit),
        Source::Words(_) => Some(Kind::Int),
        Source::Reals(_) => Some(Kind::Real),
        Source::Range(_) if v.is_list() => Some(Kind::Int),
        _ => None,
    }
}

pub(super) fn bind<'a>(
    regs: &'a mut [V],
    ids: &[usize],
    saved: &'a mut [V],
    vectors: &[Vector],
) -> Option<Memory<'a>> {
    // Distinct names may refer to the same cell on a later call.
    fn columns<'a, const N: usize>(
        regs: &'a mut [V],
        ids: [usize; N],
        saved: &'a mut [V],
        vectors: &[Vector],
    ) -> Option<Memory<'a>> {
        let mut cells = regs.get_disjoint_mut(ids).ok()?.into_iter();
        let mut snapshots = saved.iter_mut();
        // Preserve instruction order even when a read-only argument
        // appears between two stores. Only registers can be written.
        vectors
            .iter()
            .map(|&input| {
                let value = if input.place.immutable().is_some() {
                    snapshots.next()?
                } else {
                    cells.next()?
                };
                Column::bind(value, input)
            })
            .collect()
    }
    match *ids {
        [] => columns(regs, [], saved, vectors),
        [a] => columns(regs, [a], saved, vectors),
        [a, b] => columns(regs, [a, b], saved, vectors),
        [a, b, c] => columns(regs, [a, b, c], saved, vectors),
        [a, b, c, d] => columns(regs, [a, b, c, d], saved, vectors),
        _ => None,
    }
}

impl<'a> Column<'a> {
    fn bind(v: &'a mut V, input: Vector) -> Option<Self> {
        if input.written && !matches!(input.place, Place::Cell(_)) {
            return None;
        }
        if let (Source::Range(first), len) = Source::from(v)? {
            if input.kind != Kind::Int || !v.is_list() {
                return None;
            }
            if len > 0 {
                first.checked_add(i64::try_from(len - 1).ok()?)?;
            }
            return Some(Self::Range {
                first,
                len,
                owner: input.written.then_some(v),
            });
        }
        if input.written {
            return Some(Self::Write(v.writable_words(input.kind.base())?));
        }
        Some(Self::Read(match (input.kind, Source::from(v)?.0) {
            (Kind::Int, Source::Words(xs))
            | (Kind::Bit, Source::Bits(xs))
            | (Kind::Real, Source::Reals(xs)) => xs,
            _ => return None,
        }))
    }

    #[inline]
    pub(super) fn get(&self, index: i64) -> Option<i64> {
        let i = usize::try_from(index).ok()?;
        match self {
            Self::Read(xs) => xs.get(i).copied(),
            Self::Write(xs) => xs.get(i).copied(),
            Self::Range { first, len, .. } => (i < *len).then(|| *first + index),
        }
    }

    #[inline]
    pub(super) fn write(&mut self, index: i64, x: i64) -> Option<()> {
        let i = usize::try_from(index).ok()?;
        match self {
            Self::Read(_) => None,
            Self::Write(xs) => {
                *xs.get_mut(i)? = x;
                Some(())
            }
            Self::Range { first, len, owner } => {
                if i >= *len || *len > MAX_CELLS {
                    return None;
                }
                // LoopColumns.range and read. The last value fits by
                // the binding check, and no other cell is modified.
                let v = owner.take()?;
                let words = (0..*len).map(|j| *first + j as i64).collect();
                *v = V::packed(Base::Int, words, None);
                let xs = v
                    .writable_words(Base::Int)
                    .expect("new packed integer vector");
                xs[i] = x;
                *self = Self::Write(xs);
                Some(())
            }
        }
    }
}
