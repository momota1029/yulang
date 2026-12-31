//! A map owns its result until every row has been checked. A handler cut
//! or a failed iteration drops this buffer without exposing the prefix.
use super::*;

pub(super) enum Output {
    None,
    Scalar(Base, Vec<i64>),
    Pairs(Vec<[i64; 2]>),
}

impl Output {
    pub(super) fn new(plan: &Plan, len: usize) -> Option<Self> {
        fn allocate<T: Default + Clone>(len: usize) -> Option<Vec<T>> {
            let mut rows = Vec::new();
            rows.try_reserve_exact(len).ok()?;
            rows.resize(len, T::default());
            Some(rows)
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
            Self::Scalar(_, xs) => xs,
            Self::Pairs(xs) => xs.as_flattened_mut(),
        }
    }

    pub(super) fn finish(self) -> V {
        match self {
            Self::None => unreachable!("a map must collect at least one field"),
            Self::Scalar(base, xs) => V::packed(base, xs, None),
            Self::Pairs(xs) => V::pairs(xs),
        }
    }
}
