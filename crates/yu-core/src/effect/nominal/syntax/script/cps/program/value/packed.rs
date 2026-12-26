//! Number lists and rectangular lists of number lists. A row is a
//! shared view, so extracting it or capturing it in a continuation
//! never depends on the lifetime of the traversal's scratch space.
use super::*;
use std::num::NonZeroUsize;

#[derive(Clone)]
pub(in super::super) struct Packed {
    base: Base,
    storage: Storage,
}

#[derive(Clone)]
enum Storage {
    Vector(Vec<i64>),
    Rows(Rc<Vec<i64>>, NonZeroUsize),
    Row(Rc<Vec<i64>>, usize, usize),
}

impl Sequence {
    // A dense value can keep a whole immutable vector or rectangle.
    // Prefixes and single rows could retain much larger backing stores.
    pub(super) fn full_floats(&self) -> Option<&[f64]> {
        let Self::Packed(Packed {
            base: Base::Float,
            storage,
        }) = self
        else {
            return None;
        };
        let words = match storage {
            Storage::Vector(words) => words,
            Storage::Rows(words, _) => words.as_ref(),
            Storage::Row(..) => return None,
        };
        if words.capacity() > 2 * words.len() {
            return None;
        }
        dense::float_slice(words)
    }
}

impl V {
    // Rc::make_mut detaches existing readers, including weak references
    // used to certify an immutable column. A matrix row has its own owner
    // and is materialized by the ordinary list update instead.
    pub(in super::super) fn writable_words(&mut self, expected: Base) -> Option<&mut [i64]> {
        let Self::List(skip, sequence) = self else {
            return None;
        };
        if !matches!(&**sequence, Sequence::Packed(Packed { base, storage: Storage::Vector(_) }) if *base == expected)
        {
            return None;
        }
        let Sequence::Packed(Packed {
            storage: Storage::Vector(xs),
            ..
        }) = Rc::make_mut(sequence)
        else {
            unreachable!()
        };
        xs.get_mut(*skip as usize..)
    }

    pub(in super::super) fn packed(
        base: Base,
        words: Vec<i64>,
        width: Option<NonZeroUsize>,
    ) -> Self {
        debug_assert!(matches!(base, Base::Int | Base::Float | Base::Bool));
        debug_assert!(base != Base::Bool || words.iter().all(|&x| matches!(x, 0 | 1)));
        let storage = if let Some(w) = width {
            debug_assert!(words.len().is_multiple_of(w.get()));
            Storage::Rows(Rc::new(words), w)
        } else {
            Storage::Vector(words)
        };
        Self::List(0, Rc::new(Sequence::Packed(Packed { base, storage })))
    }

    pub(in super::super) fn real_rows(&self) -> Option<(usize, &[i64])> {
        let Self::List(skip, sequence) = self else {
            return None;
        };
        let Sequence::Packed(Packed {
            base: Base::Float,
            storage: Storage::Rows(data, width),
        }) = sequence.storage()
        else {
            return None;
        };
        // Prefix bounds and offsets count rows, not scalar slots.
        let width = width.get();
        let rows = *skip as usize * width..sequence.len() * width;
        Some((width, data.get(rows)?))
    }
}

impl Packed {
    pub(in super::super) fn vector(&self) -> Option<(Base, &[i64])> {
        let xs = match &self.storage {
            Storage::Vector(xs) => xs.as_slice(),
            Storage::Row(xs, start, end) => &xs[*start..*end],
            Storage::Rows(..) => return None,
        };
        Some((self.base, xs))
    }

    pub(super) fn matches(&self, item: &Shape) -> bool {
        match self.storage {
            Storage::Rows(..) => {
                matches!(item, Shape::List(row) if matches!(row.as_ref(), Shape::Number(t) if *t == self.base))
            }
            _ => matches!(item, Shape::Number(t) if *t == self.base),
        }
    }

    pub(super) fn kind(&self) -> Elements {
        match self.storage {
            Storage::Rows(..) => Elements::Plain,
            _ => Elements::Numbers(self.base),
        }
    }

    pub(super) fn len(&self) -> usize {
        match &self.storage {
            Storage::Vector(data) => data.len(),
            Storage::Rows(data, width) => data.len() / width.get(),
            Storage::Row(_, start, end) => end - start,
        }
    }

    pub(super) fn get(&self, i: usize) -> Run<V> {
        if let Storage::Rows(data, width) = &self.storage {
            if i >= self.len() {
                return Err(Invalid);
            }
            let start = i * width.get();
            let row = Self {
                base: self.base,
                storage: Storage::Row(data.clone(), start, start + width.get()),
            };
            return Ok(V::List(0, Rc::new(Sequence::Packed(row))));
        }
        let (base, data) = self.vector().ok_or(Invalid)?;
        let x = *data.get(i).ok_or(Invalid)?;
        match base {
            Base::Float => Ok(V::Float(x as u64)),
            Base::Int => Ok(V::Small(x)),
            Base::Bool => Ok(V::Bit(x != 0)),
            _ => Err(Invalid),
        }
    }
}
