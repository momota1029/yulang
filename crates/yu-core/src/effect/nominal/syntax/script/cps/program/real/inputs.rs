//! Number the inputs of a repeatedly called closure. Retain paths and
//! expected entry ids. The entire environment belongs to the current call.
use super::{Base, Projection, value::V};

pub(in super::super) const LIMIT: usize = 32;

#[derive(Clone, Copy, Debug, PartialEq)]
pub(in super::super) enum Path {
    Up(u32),
    Global(u32),
    Local(u32),
    Captured(u8, u32),
    Field(u8, u32),
    Callee(u8),
    Argument(u8, u8),
}

// A position and its immediate field identify one numeric input.
// Only traversal-local plans have access to the source list.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(in super::super) struct Read {
    pub index: u8,
    // The induction position and its increment for this read.
    pub turn: Option<(u8, u8)>,
    pub field: Option<u32>,
}

#[derive(Clone, Copy, Debug)]
pub(in super::super) enum Kind {
    Value(u8),
    // Position holding the gathered word and the subscript used by
    // this read. A captured list can supply more than one column.
    Column(u8, Option<Read>),
    Width(Option<Base>),
    Callable(u32),
    Prefix(u8),
    Product,
}

#[derive(Debug)]
pub(in super::super) struct Input {
    pub path: Path,
    pub kind: Kind,
}

impl Path {
    // The builder and every use follow the same path. A changed
    // receiver layout must go through the normal field lookup.
    pub(in super::super) fn read<'a>(
        self,
        p: &super::Program,
        up: &'a [V],
        earlier: &[&'a V],
    ) -> Option<&'a V> {
        let value = match self {
            // Only a traversal built against the current call may read
            // globals. A reusable scalar plan cannot bind this input.
            Self::Global(_) | Self::Local(_) => return None,
            Self::Up(i) => up.get(i as usize)?,
            Self::Callee(parent) => {
                let V::Partial(part) = earlier[parent as usize] else {
                    return None;
                };
                &part.callee
            }
            Self::Argument(parent, i) => {
                let V::Partial(part) = earlier[parent as usize] else {
                    return None;
                };
                part.args.get(i as usize)?
            }
            Self::Captured(parent, i) => {
                let V::Closure(_, f) = earlier[parent as usize] else {
                    return None;
                };
                f.captures.get(i as usize)?
            }
            Self::Field(parent, index) => {
                let Projection::Named(name) = &p.projections[index as usize] else {
                    return None;
                };
                earlier[parent as usize].named_field(name).ok()?
            }
        };
        value.numeric_view()
    }
}
