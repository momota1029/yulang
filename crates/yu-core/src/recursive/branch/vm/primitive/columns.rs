//! Column operations private to bundled programs. Public table and grouping
//! records, missing-value policy and diagnostics stay in Yulang.
use super::{List, Op, Value};

mod levels;
mod numbers;
mod rectangle;
pub(crate) use levels::encode;
pub(super) use numbers::required_list;
pub(crate) use numbers::{parse_column, required};
pub(crate) use rectangle::{Rectangle, rectangle};

impl Op {
    pub(crate) fn column(name: &str) -> Option<Self> {
        Some(match name {
            "str_levels" => Self::Levels,
            "str_numbers" => Self::Numbers,
            "str_required" => Self::Required,
            "str_cells" => Self::Cells,
            "str_rows" => Self::Rows,
            "str_project" => Self::Project,
            _ => return None,
        })
    }

    // Keep a view borrowed through the entire conversion. Only the
    // first spelling of each distinct key must survive the grouping.
    pub(super) fn project(self, list: &List) -> Option<(List, List)> {
        if matches!(self, Self::Levels)
            && let Some(result) = levels::delimited(list)
        {
            return Some(result);
        }
        if let Some(fields) = list.fields() {
            return match self {
                Self::Levels => levels::from_fields(fields),
                Self::Numbers => numbers::from_fields(fields.map(Some)),
                _ => None,
            };
        }
        match self {
            Self::Levels => levels::levels(list.slice()),
            Self::Numbers => numbers::numbers(list.slice()),
            _ => None,
        }
    }
}
