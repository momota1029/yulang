//! A primitive has an ordinary entry with strict, curried parameters.
//! On saturation the values already occupy consecutive registers.
//! No extra return frame or register shuffle is required.
use super::*;
use crate::recursive::branch::primitive::Op;
use value::{V, dense::Array};

#[derive(Debug, Clone, Copy, Hash, PartialEq, Eq)]
#[cfg_attr(not(target_family = "wasm"), derive(Serialize, Deserialize))]
pub(super) enum Builtin {
    Vector,
    Matrix,
    Dot,
    Qr,
    Native(Op),
    Abort,
    Length,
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
            Self::Length | Self::Abort | Self::Vector | Self::Matrix => 1,
            Self::Native(Op::SliceRange) => 2,
            Self::Native(op) => op.signature().0.len(),
            Self::Dot | Self::Qr => 2,
        }
    }

    pub fn run(self, p: &Program, args: &[V]) -> Run<V> {
        match (self, args) {
            (Self::Native(Op::Encode), args) => {
                let layout = p.bytes.clone().ok_or(Invalid)?;
                let fields = vec![V::native(Op::Encode, args)?];
                Ok(V::Struct(
                    std::rc::Rc::new(value::Instance { layout, fields }),
                    false,
                ))
            }
            (Self::Native(op), args) => V::native(op, args),
            (Self::Abort, [x]) => Err(RuntimeError::Abort(x.text()?.into())),
            (Self::Length, [x]) => Ok(V::pack(Value::Num(x.len()?.into()))),
            (Self::Vector, [x]) => Array::build(x, false),
            (Self::Matrix, [x]) => Array::build(x, true),
            (Self::Dot, [V::Dense(a), V::Dense(b)]) => a.dot(b),
            (Self::Qr, [state, rows]) => Array::qr(state, rows),
            _ => Err(Invalid),
        }
    }
}
