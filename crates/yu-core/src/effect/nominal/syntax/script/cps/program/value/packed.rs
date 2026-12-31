//! Number lists, integer pairs, and rectangular number lists. A matrix row is a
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
    Fill(Box<fill::Fill>),
    Pairs(Vec<[i64; 2]>),
    Series(Rc<series::Series>),
    Products(Rc<ProductColumn>),
    Rows(Rc<Vec<i64>>, NonZeroUsize),
    Row(Rc<Vec<i64>>, usize, usize),
}

mod fill;
mod layout;
mod series;
use layout::ProductColumn;
pub(in super::super) use layout::{Row, RowLayout};
pub(in super::super) use series::{PairRows, Progression};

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
            Storage::Fill(_)
            | Storage::Row(..)
            | Storage::Pairs(_)
            | Storage::Series(_)
            | Storage::Products(_) => {
                return None;
            }
        };
        if words.capacity() > 2 * words.len() {
            return None;
        }
        dense::float_slice(words)
    }
}

impl V {
    // Direct access without materializing a fill. Require a whole dense
    // integer vector. A prefix, a tail or a matrix row is not eligible.
    pub(in super::super) fn direct_int_words(&self) -> Option<&[i64]> {
        let Self::List(0, sequence) = self else {
            return None;
        };
        let Sequence::Packed(Packed {
            base: Base::Int,
            storage: Storage::Vector(words),
        }) = &**sequence
        else {
            return None;
        };
        Some(words)
    }

    // Rc::make_mut detaches existing readers, including weak references
    // used to certify an immutable column. A matrix row has its own owner
    // and is materialized by the ordinary list update instead.
    pub(in super::super) fn writable_words(&mut self, expected: Base) -> Option<&mut [i64]> {
        let Self::List(skip, sequence) = self else {
            return None;
        };
        if !matches!(&**sequence, Sequence::Packed(Packed { base, storage: Storage::Vector(_) | Storage::Fill(_) }) if *base == expected)
        {
            return None;
        }
        let Sequence::Packed(data) = Rc::make_mut(sequence) else {
            unreachable!()
        };
        if let Storage::Fill(f) = &mut data.storage {
            data.storage = Storage::Vector(f.take_words()?);
        }
        let Storage::Vector(xs) = &mut data.storage else {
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

    pub(in super::super) fn pairs(rows: Vec<[i64; 2]>) -> Self {
        Self::List(
            0,
            Rc::new(Sequence::Packed(Packed {
                base: Base::Int,
                storage: Storage::Pairs(rows),
            })),
        )
    }

    // Offsets and prefix bounds count pairs, including after multiple slices.
    pub(in super::super) fn pair_rows(&self) -> Option<PairRows<'_>> {
        let Self::List(skip, sequence) = self else {
            return None;
        };
        let Sequence::Packed(Packed { storage, .. }) = sequence.storage() else {
            return None;
        };
        let bounds = *skip as usize..sequence.len();
        match storage {
            Storage::Pairs(rows) => Some(PairRows::Dense(rows.get(bounds)?)),
            Storage::Series(series) => Some(PairRows::Series(series.window(bounds)?)),
            _ => None,
        }
    }

    pub(in super::super) fn integer_pairs(&self) -> Option<&[[i64; 2]]> {
        self.pair_rows()?.contiguous()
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
            Storage::Fill(f) => f.words()?,
            Storage::Row(xs, start, end) => &xs[*start..*end],
            Storage::Rows(..) | Storage::Pairs(_) | Storage::Series(_) | Storage::Products(_) => {
                return None;
            }
        };
        Some((self.base, xs))
    }

    pub(super) fn matches(&self, item: &Shape) -> bool {
        match self.storage {
            // Widening can change a leaf or project a record. The checked
            // conversion must still visit every row in the visible slice.
            Storage::Products(_) => false,
            Storage::Pairs(_) | Storage::Series(_) => matches!(item, Shape::Tuple(fields)
                if fields.len() == 2 && fields.iter().all(|f| matches!(f, None | Some(Shape::Number(Base::Int))))),
            Storage::Rows(..) => {
                matches!(item, Shape::List(row) if matches!(row.as_ref(), Shape::Number(t) if *t == self.base))
            }
            _ => matches!(item, Shape::Number(t) if *t == self.base),
        }
    }

    pub(super) fn kind(&self) -> Elements {
        match self.storage {
            Storage::Rows(..) | Storage::Pairs(_) | Storage::Series(_) | Storage::Products(_) => {
                Elements::Plain
            }
            _ => Elements::Numbers(self.base),
        }
    }

    pub(super) fn len(&self) -> usize {
        match &self.storage {
            Storage::Vector(data) => data.len(),
            Storage::Fill(f) => f.len,
            Storage::Pairs(rows) => rows.len(),
            Storage::Series(rows) => rows.len(),
            Storage::Products(data) => data.words.len() / data.layout.width,
            Storage::Rows(data, width) => data.len() / width.get(),
            Storage::Row(_, start, end) => end - start,
        }
    }

    pub(super) fn get(&self, i: usize) -> Run<V> {
        if let Storage::Fill(f) = &self.storage {
            return f.get(i).map(V::Small).ok_or(Invalid);
        }
        if let Storage::Products(data) = &self.storage {
            let width = data.layout.width;
            let row = data.words.chunks_exact(width).nth(i).ok_or(Invalid)?;
            return data.layout.root.expand(&mut row.iter());
        }
        if let Some([a, b]) = match &self.storage {
            Storage::Pairs(rows) => Some(*rows.get(i).ok_or(Invalid)?),
            Storage::Series(rows) if i < rows.len() => Some(rows.at(i)),
            _ => None,
        } {
            return Ok(V::components(smallvec::smallvec![V::Small(a), V::Small(b)]));
        }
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pair_windows_preserve_bounds_and_tuple_conversions() -> Run<()> {
        let original = V::pairs((0..12).map(|x| [x, -x]).collect());
        let mid = original
            .project(&Projection::Rest(2, 1))?
            .project(&Projection::Rest(1, 2))?;
        assert_eq!(
            mid.integer_pairs().unwrap(),
            &original.integer_pairs().unwrap()[3..9]
        );
        assert!(matches!(mid.at(5)?, V::Tuple(_, false)));
        assert!(mid.at(6).is_err());
        let list = |base| {
            Shape::List(Arc::new(Shape::Tuple(
                [Some(Shape::Number(base)), None].into(),
            )))
        };
        assert_eq!(
            mid.clone().widen(Some(&list(Base::Int)))?.integer_pairs(),
            mid.integer_pairs()
        );
        let floats = mid.clone().widen(Some(&list(Base::Float)))?;
        assert!(matches!(floats.at(0)?.at(0)?, V::Float(x) if x == 3f64.to_bits()));
        assert!(matches!(floats.at(0)?.at(1)?, V::Small(-3)));
        assert_eq!(original.integer_pairs().unwrap().len(), 12);
        assert!(matches!(mid.at(0)?.at(0)?, V::Small(3)));
        Ok(())
    }
}
