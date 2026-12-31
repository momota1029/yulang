//! A map owns its result until every row has been checked. A handler cut
//! or a failed iteration drops this buffer without exposing the prefix.
use super::*;

pub(super) enum Output {
    None,
    Scalar(Base, Vec<i64>),
    Pairs(Vec<[i64; 2]>),
    Products(Arc<RowLayout>, Vec<i64>),
}

impl Output {
    pub(super) fn new(body: &Template, len: usize) -> Option<Self> {
        fn allocate<T: Default + Clone>(len: usize) -> Option<Vec<T>> {
            let mut rows = Vec::new();
            rows.try_reserve_exact(len).ok()?;
            rows.resize(len, T::default());
            Some(rows)
        }
        let plan = &body.plan;
        if let Some(layout) = &body.layout {
            let width = layout.width;
            let words = len.checked_mul(width)?;
            if width != plan.mapped.len() || !(1..=16).contains(&width) || words > lanes::MAX_CELLS
            {
                return None;
            }
            return Some(Self::Products(layout.clone(), allocate(words)?));
        }
        Some(match plan.mapped.as_slice() {
            [] => Self::None,
            &[id] => {
                let base = match plan.nodes[id].kind {
                    Kind::Int => Base::Int,
                    Kind::Real => Base::Float,
                    Kind::Bit => Base::Bool,
                };
                Self::Scalar(base, allocate(len)?)
            }
            [_, _] if len <= lanes::MAX_CELLS / 2 => Self::Pairs(allocate(len)?),
            _ => return None,
        })
    }

    pub(super) fn words(&mut self) -> &mut [i64] {
        match self {
            Self::None => &mut [],
            Self::Scalar(_, xs) | Self::Products(_, xs) => xs,
            Self::Pairs(xs) => xs.as_flattened_mut(),
        }
    }

    pub(super) fn finish(self) -> V {
        match self {
            Self::None => unreachable!("a map must collect at least one field"),
            Self::Scalar(base, xs) => V::packed(base, xs, None),
            Self::Pairs(xs) => V::pairs(xs),
            Self::Products(layout, xs) => V::product_column(layout, xs),
        }
    }
}
