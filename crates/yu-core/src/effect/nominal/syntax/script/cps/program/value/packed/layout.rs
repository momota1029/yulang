//! A strict map computes every word before publishing its result.
//! The immutable layout contains only constructors, never instructions,
//! closures or references to a register file.
use super::*;

pub(super) struct ProductColumn {
    pub(super) words: Vec<i64>,
    pub(super) layout: Arc<RowLayout>,
}

pub(in super::super::super) struct RowLayout {
    pub(in super::super::super) width: usize,
    pub(in super::super::super) root: Row,
}

pub(in super::super::super) enum Row {
    Integer,
    Tuple(Vec<Row>),
    List(Vec<Row>),
    // A length word followed by this many payload words, including
    // padding. A nested row must advance to its next sibling.
    Prefix(Vec<Row>, usize),
    Record(Arc<[Arc<str>]>, Vec<Row>),
}

impl V {
    pub(in super::super::super) fn product_column(layout: Arc<RowLayout>, words: Vec<i64>) -> Self {
        debug_assert!(layout.width > 0 && words.len().is_multiple_of(layout.width));
        let storage = Storage::Products(Rc::new(ProductColumn { words, layout }));
        Self::List(
            0,
            Rc::new(Sequence::Packed(Packed {
                base: Base::Int,
                storage,
            })),
        )
    }

    pub(in super::super::super) fn product_words(&self) -> Option<(&Arc<RowLayout>, &[i64])> {
        let Self::List(skip, sequence) = self else {
            return None;
        };
        let Sequence::Packed(Packed {
            storage: Storage::Products(data),
            ..
        }) = sequence.storage()
        else {
            return None;
        };
        let width = data.layout.width;
        let visible = *skip as usize * width..sequence.len() * width;
        Some((&data.layout, data.words.get(visible)?))
    }
}

impl Row {
    pub(super) fn expand(&self, words: &mut std::slice::Iter<'_, i64>) -> Run<V> {
        Ok(match self {
            Self::Integer => V::Small(*words.next().ok_or(Invalid)?),
            Self::Tuple(fields) => {
                V::components(fields.iter().map(|f| f.expand(words)).collect::<Run<_>>()?)
            }
            Self::List(items) => Self::list(items, words)?,
            Self::Prefix(items, width) => {
                let len = usize::try_from(*words.next().ok_or(Invalid)?).map_err(|_| Invalid)?;
                let (row, tail) = words.as_slice().split_at_checked(*width).ok_or(Invalid)?;
                *words = tail.iter();
                Self::list(items.get(..len).ok_or(Invalid)?, &mut row.iter())?
            }
            Self::Record(names, fields) => {
                let mut map = BTreeMap::new();
                for (name, field) in names.iter().zip(fields) {
                    map.insert(name.clone(), field.expand(words)?);
                }
                V::record(map)
            }
        })
    }

    fn list(items: &[Row], words: &mut std::slice::Iter<'_, i64>) -> Run<V> {
        Ok(match items {
            [] => V::Empty,
            [item] => V::single(item.expand(words)?),
            _ => V::flat(items.iter().map(|f| f.expand(words)).collect::<Run<_>>()?),
        })
    }
}
