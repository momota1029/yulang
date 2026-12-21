//! A primitive has an ordinary entry with strict, curried parameters.
//! The instruction can only occur inside that entry. Its arguments
//! already occupy consecutive registers, in source order.
use super::*;
use value::{V, dense::Array};

#[derive(Debug, Clone, Copy, Hash, PartialEq, Eq)]
pub(super) enum Builtin {
    Vector,
    Matrix,
    Dot,
    Qr,
}

impl Builtin {
    pub fn lookup(name: &str) -> Option<Self> {
        Some(match name {
            "vec" => Self::Vector,
            "mat" => Self::Matrix,
            "dot" => Self::Dot,
            "qr_update" => Self::Qr,
            _ => return None,
        })
    }

    pub fn arity(self) -> usize {
        match self {
            Self::Vector | Self::Matrix => 1,
            Self::Dot | Self::Qr => 2,
        }
    }

    pub fn run(self, args: &[V]) -> Run<V> {
        match (self, args) {
            (Self::Vector, [x]) => Array::build(x, false),
            (Self::Matrix, [x]) => Array::build(x, true),
            (Self::Dot, [V::Dense(a), V::Dense(b)]) => a.dot(b),
            (Self::Qr, [state, rows]) => Array::qr(state, rows),
            _ => Err(Invalid),
        }
    }
}
