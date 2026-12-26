//! Column operations private to bundled programs. Public table and grouping
//! records, missing-value policy and diagnostics stay in Yulang.
use super::{List, Op, Value};

mod levels;
mod numbers;
pub(crate) use levels::encode;
pub(crate) use numbers::parse_column;

impl Op {
    pub(crate) fn column(name: &str) -> Option<Self> {
        Some(match name {
            "str_levels" => Self::Levels,
            "str_numbers" => Self::Numbers,
            "str_cells" => Self::Cells,
            _ => return None,
        })
    }

    pub(super) fn project(self, items: &[Value]) -> Option<(List, List)> {
        match self {
            Self::Levels => levels::levels(items),
            Self::Numbers => numbers::numbers(items),
            _ => None,
        }
    }
}
