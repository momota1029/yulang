//! An activation owns its read-only inputs. List views retain the original
//! owner and both visible bounds. Only a storage description may enter a cache.
use super::{Kind, V, Word, batch::Source, state, value::Sequence};
use std::collections::VecDeque;

pub(super) struct Column {
    storage: Storage,
    kind: Kind,
    len: usize,
}

enum Storage {
    Shared(V),
    Pairs(V),
    Products(V),
    Range(i64),
    Single(i64),
    Checked(Box<[i64]>),
}

impl Column {
    // One borrowed column, two adjacent words per logical index.
    // Keep its guard distinct from an ordinary integer vector.
    pub(super) fn pairs(value: &V) -> Option<Self> {
        let (owner, n) = value.pair_owner()?;
        let len = n.checked_mul(2)?;
        Some(Self {
            storage: Storage::Pairs(owner),
            kind: Kind::Int,
            len,
        })
    }

    pub(super) fn products(value: &V) -> Option<Self> {
        let (_, words) = value.product_words()?;
        Some(Self {
            storage: Storage::Products(value.clone()),
            kind: Kind::Int,
            len: words.len(),
        })
    }

    pub(super) fn layout(&self) -> Option<&super::Arc<super::RowLayout>> {
        let Storage::Products(value) = &self.storage else {
            return None;
        };
        Some(value.product_words()?.0)
    }

    pub(super) fn is_pairs(&self) -> bool {
        matches!(self.storage, Storage::Pairs(_))
    }

    pub(super) fn new(value: &V) -> Option<Self> {
        if !value.is_list() {
            return None;
        }
        if let V::List(skip, seq) = value {
            // Never inspect the first hidden element of an empty view.
            let len = seq.len().checked_sub(*skip as usize)?;
            if len == 0 {
                return Some(Self {
                    storage: Storage::Shared(V::Empty),
                    kind: Kind::Int,
                    len,
                });
            }
            if let Sequence::One(x, _) = seq.storage() {
                let (kind, word) = Kind::pack(Word::number(x)?)?;
                return Some(Self {
                    storage: Storage::Single(word),
                    kind,
                    len,
                });
            }
        }
        let (source, len) = Source::from(value)?;
        let (storage, kind) = match source {
            Source::Range(first) => {
                state::IntegerRange::new(first, len)?;
                (Storage::Range(first), Kind::Int)
            }
            Source::Words(_) => (Storage::Shared(value.clone()), Kind::Int),
            Source::Reals(_) => (Storage::Shared(value.clone()), Kind::Real),
            Source::Bits(_) => (Storage::Shared(value.clone()), Kind::Bit),
            // A sample can suggest a specialization but cannot prove the
            // entire column homogeneous. Check each read until prepared.
            Source::Flat(xs, skip) => {
                let (kind, _) = Kind::pack(Word::number(xs.get(skip)?)?)?;
                (Storage::Shared(value.clone()), kind)
            }
        };
        Some(Self { storage, kind, len })
    }

    // A repeatedly visited short lookup table can pay for one checked
    // conversion. A failed conversion is only a missed optimization:
    // a differently tagged value might lie on an unvisited path.
    pub(super) fn prepare(&mut self, budget: &mut usize) {
        if self.len > *budget {
            return;
        }
        let Some(view @ View::Flat(..)) = self.view() else {
            return;
        };
        *budget -= self.len;
        if let Some(words) = (0..self.len)
            .map(|i| view.get(i as i64))
            .collect::<Option<Box<[_]>>>()
        {
            self.storage = Storage::Checked(words);
        }
    }

    pub(super) fn kind(&self) -> Kind {
        self.kind
    }

    pub(super) fn view(&self) -> Option<View<'_>> {
        Some(match &self.storage {
            Storage::Single(x) => View::Words(std::slice::from_ref(x).get(..self.len)?),
            Storage::Range(first) => View::Range(*first, self.len),
            Storage::Checked(words) => View::Words(words),
            Storage::Pairs(value) => View::Pairs(value.pair_rows()?),
            Storage::Products(value) => View::Words(value.product_words()?.1),
            Storage::Shared(value) => match Source::from(value)?.0 {
                Source::Words(xs) | Source::Bits(xs) | Source::Reals(xs) => View::Words(xs),
                Source::Flat(xs, skip) => View::Flat(xs, skip, self.len, self.kind),
                Source::Range(_) => return None,
            },
        })
    }
}

pub(super) enum View<'a> {
    Words(&'a [i64]),
    Pairs(super::value::PairRows<'a>),
    Range(i64, usize),
    Flat(&'a VecDeque<V>, usize, usize, Kind),
}

impl View<'_> {
    #[inline]
    pub(super) fn get(&self, index: i64) -> Option<i64> {
        let i = usize::try_from(index).ok()?;
        match *self {
            Self::Words(xs) => xs.get(i).copied(),
            Self::Pairs(w) => Some(w.get(i / 2)?[i % 2]),
            Self::Range(first, len) => (i < len).then(|| first + index),
            Self::Flat(xs, skip, len, expected) => {
                if i >= len {
                    return None;
                }
                let (kind, word) = Kind::pack(Word::number(xs.get(skip + i)?)?)?;
                (kind == expected).then_some(word)
            }
        }
    }
}
