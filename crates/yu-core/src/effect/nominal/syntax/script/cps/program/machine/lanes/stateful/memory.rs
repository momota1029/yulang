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

    // Keep the dense store in the interpreter even when the code for
    // materializing a range would exceed the compiler's inline budget.
    #[inline(always)]
    pub(super) fn write(&mut self, index: i64, x: i64) -> Option<()> {
        let i = usize::try_from(index).ok()?;
        let Self::Write(xs) = self else {
            return self.write_lazy(i, x);
        };
        *xs.get_mut(i)? = x;
        Some(())
    }

    #[inline(never)]
    fn write_lazy(&mut self, i: usize, x: i64) -> Option<()> {
        if let Self::Range { range, owner } = self {
            owner.as_ref()?;
            let updated = range.updated(i, x)?;
            let v = owner.take()?;
            *v = updated;
            let xs = v
                .writable_words(Base::Int)
                .expect("new packed integer vector");
            *self = Self::Write(xs);
            return Some(());
        }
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

// Ordered.preflight. Even a valid range index can fail to materialize.
// Prepare lazy columns without changing a logical value, then publish in
// source order. No guard may return to the VM once the first store runs.
pub(super) fn commit_many(columns: &mut [Column<'_>], bank: &Bank, writes: &[Store]) -> Option<()> {
    let mut prepared = [false; MAX_ARRAYS];
    for &(id, at, _) in writes {
        let index = usize::try_from(bank[at as usize]).ok()?;
        let column = &mut columns[id as usize];
        match column {
            Column::Write(xs) if index < xs.len() => (),
            Column::Range {
                range,
                owner: Some(_),
            } if index < range.len => {
                let first = range.first;
                column.write(0, first)?;
            }
            Column::Uniform {
                owner: Some(v),
                written: true,
            } if index < v.len().ok()? => {
                if !prepared[id as usize] {
                    let count = writes.iter().filter(|w| w.0 == id).count();
                    if !v.prepare_fill_batch(count) {
                        column.expand_uniform()?;
                    }
                    prepared[id as usize] = true;
                }
            }
            _ => return None,
        }
    }
    for &(id, at, src) in writes {
        let index = bank[at as usize] as usize;
        let value = bank[src as usize];
        match &mut columns[id as usize] {
            Column::Write(xs) => xs[index] = value,
            Column::Uniform { owner: Some(v), .. } => {
                assert!(v.patch_fill(&[(index, value)]));
            }
            _ => unreachable!("prepared writable column"),
        }
    }
    Some(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_a_valid_owned_range_store_switches_to_dense_writes() {
        let range = || state::IntegerRange::new(5, 3).unwrap();
        let mut read = Column::Range {
            range: range(),
            owner: None,
        };
        assert_eq!(read.write(1, 99), None);
        assert_eq!(read.get(1), Some(6));

        let mut owner = V::Small(0);
        let mut col = Column::Range {
            range: range(),
            owner: Some(&mut owner),
        };
        for i in [-1, 3] {
            assert_eq!(col.write(i, 42), None);
            assert!(matches!(col, Column::Range { owner: Some(_), .. }));
        }
        assert_eq!(col.write(1, 99), Some(()));
        assert!(matches!(col, Column::Write(_)));
        assert_eq!(col.write(2, 11), Some(()));
        assert_eq!(col.write(3, 0), None);
        assert_eq!([0, 1, 2].map(|i| col.get(i)), [Some(5), Some(99), Some(11)]);
    }

    #[test]
    fn failure_on_another_column_cannot_publish_the_first_write() {
        let mut bank = [0; BANK_WORDS];
        bank[2] = 77;
        let mut dense = [11];
        let mut lazy = V::repeated_int(5, 1024);
        let mut owner = V::Small(0);
        let mut columns = [
            Column::Write(&mut dense),
            Column::Uniform {
                owner: Some(&mut lazy),
                written: true,
            },
            Column::Range {
                range: state::IntegerRange::new(0, MAX_CELLS + 1).unwrap(),
                owner: Some(&mut owner),
            },
        ];
        // In bounds, but the last column is too large to materialize.
        let writes = [(0, 0, 2), (1, 0, 2), (2, 0, 2)];
        assert!(commit_many(&mut columns, &bank, &writes).is_none());
        for bad in [-1, 1024] {
            bank[3] = bad;
            assert!(commit_many(&mut columns, &bank, &[(0, 0, 2), (1, 3, 2)]).is_none());
        }
        assert_eq!(columns[0].get(0), Some(11));
        assert_eq!(columns[1].get(0), Some(5));
    }
}
