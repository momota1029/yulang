//! Transport first-class values in the original graph interpreter.
use super::V;
use std::rc::Rc;
pub use yu_core::effect::nominal::syntax::script::cps::visibility::{Crossing, Visibility};

impl V {
    pub fn transported(self, edge: Crossing) -> Self {
        match self {
            Self::Crossed(prior, inner) if prior == edge.inverse() => Rc::unwrap_or_clone(inner),
            Self::Closure(..) | Self::Resume(..) | Self::Crossed(..) => {
                Self::Crossed(edge, Rc::new(self))
            }
            scalar => scalar,
        }
    }
}
