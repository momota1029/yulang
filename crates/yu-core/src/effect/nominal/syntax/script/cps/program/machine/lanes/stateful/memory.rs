//! Bind distinct locations, never cached addresses. A range stays lazy
//! until its first successful store. Uniform integer columns keep their
//! bounded changes until a consumer actually needs a contiguous slice.
use super::*;

pub(super) type Memory<'a> = SmallVec<[Column<'a>; MAX_ARRAYS]>;

pub(super) enum Column<'a> {
    Read(&'a [i64]),
    Write(&'a mut [i64]),
    Uniform {
        owner: Option<&'a mut V>,
        written: bool,
    },
    Range {
        range: state::IntegerRange,
        owner: Option<&'a mut V>,
    },
}

pub(super) fn kind(v: &V) -> Option<Kind> {
    // Probing a possible plan must not force a dense copy.
    if v.is_int_fill() {
        return Some(Kind::Int);
    }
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
        if v.is_int_fill() {
            return (input.kind == Kind::Int).then_some(Self::Uniform {
                owner: Some(v),
                written: input.written,
            });
        }
        if let (Source::Range(first), len) = Source::from(v)? {
            if input.kind != Kind::Int || !v.is_list() {
                return None;
            }
            return Some(Self::Range {
                range: state::IntegerRange::new(first, len)?,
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

    // A failed expansion ends this attempt. The actual register still
    // owns the complete committed prefix, including earlier patches.
    pub(super) fn expand_uniform(&mut self) -> Option<()> {
        if let Self::Uniform { owner, written } = self {
            let v = owner.take()?;
            *self = if *written {
                Self::Write(v.writable_words(Base::Int)?)
            } else {
                let (Source::Words(xs), _) = Source::from(v)? else {
                    return None;
                };
                Self::Read(xs)
            };
        }
        Some(())
    }

    #[inline]
    pub(super) fn get(&self, index: i64) -> Option<i64> {
        let i = usize::try_from(index).ok()?;
        match self {
            Self::Read(xs) => xs.get(i).copied(),
            Self::Uniform { owner, .. } => owner.as_ref()?.int_word(i),
            Self::Write(xs) => xs.get(i).copied(),
            Self::Range { range, .. } => (i < range.len).then(|| range.first + index),
        }
    }

    #[inline]
    pub(super) fn write(&mut self, index: i64, x: i64) -> Option<()> {
        let i = usize::try_from(index).ok()?;
        match self {
            Self::Read(_) | Self::Range { owner: None, .. } => None,
            Self::Write(xs) => {
                *xs.get_mut(i)? = x;
                Some(())
            }
            Self::Uniform { .. } => self.patch(i, x),
            Self::Range { range, owner } => {
                let updated = range.updated(i, x)?;
                let v = owner.take()?;
                *v = updated;
                let xs = v
                    .writable_words(Base::Int)
                    .expect("new packed integer vector");
                *self = Self::Write(xs);
                Some(())
            }
        }
    }

    // Keep detaching the owner and expanding a full patch log out of
    // the inlined dense store in the portable interpreter.
    #[inline(never)]
    fn patch(&mut self, i: usize, x: i64) -> Option<()> {
        let Self::Uniform {
            owner,
            written: true,
        } = self
        else {
            return None;
        };
        let v = owner.as_mut()?;
        if i >= v.len().ok()? {
            return None;
        }
        if !v.patch_fill(&[(i, x)]) {
            self.expand_uniform()?;
            let Self::Write(xs) = self else {
                unreachable!()
            };
            xs[i] = x;
        }
        Some(())
    }
}
