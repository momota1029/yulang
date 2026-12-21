//! The direct evaluator and the pending frames of a sending body share
//! scalar registers. Only the direct evaluator excludes suspension.
use super::super::{
    Code, Op, Primitive, Stop, V, Value, Word,
    elide::known::{Node, Operand},
    source,
};
use std::rc::Rc;

#[derive(Clone)]
pub(crate) enum Scalar {
    Small(i64),
    Bit(bool),
    Unit,
    Wide(Rc<Word>),
}

pub(super) enum Fault {
    Fuel,
    Stuck,
}

impl From<Fault> for Stop {
    fn from(fault: Fault) -> Self {
        match fault {
            Fault::Fuel => Stop::Fuel,
            Fault::Stuck => Stop::Stuck,
        }
    }
}

impl Code<'_> {
    pub(super) fn specialized(&self, pc: Operand, value: V, fuel: &mut usize) -> Result<V, Stop> {
        let param = Scalar::pack(value).ok_or(Stop::Stuck)?;
        self.scalar(pc, &param, fuel)
            .map(Scalar::unpack)
            .map_err(Stop::from)
    }

    // The direct depth bound includes nested bodies and forwarded calls.
    // Shared nodes still run on every invocation, with a fresh parameter.
    #[inline(always)]
    pub(super) fn scalar(
        &self,
        src: Operand,
        param: &Scalar,
        fuel: &mut usize,
    ) -> Result<Scalar, Fault> {
        *fuel = fuel.checked_sub(1).ok_or(Fault::Fuel)?;
        match src {
            Operand::Small(n) => Ok(Scalar::Small(n)),
            Operand::Literal(i) => self.literal(i),
            Operand::Param => Ok(param.clone()),
            Operand::Expr(i) => self.instruction(i, param, fuel),
            Operand::Suspend(_) => unreachable!("missing continuation"),
        }
    }

    fn instruction(&self, pc: usize, param: &Scalar, fuel: &mut usize) -> Result<Scalar, Fault> {
        Ok(match self.known.nodes[pc] {
            Node::Binary(op, x, y) => {
                let a = self.scalar(x, param, fuel)?;
                let b = self.scalar(y, param, fuel)?;
                Scalar::binary(op, a, b)?
            }
            Node::Branch(c, x, y) => {
                let test = self.scalar(c, param, fuel)?;
                self.scalar(
                    if matches!(test, Scalar::Bit(true)) {
                        x
                    } else {
                        y
                    },
                    param,
                    fuel,
                )?
            }
            Node::Call { body, arg } => {
                let v = self.scalar(arg, param, fuel)?;
                self.scalar(body, &v, fuel)?
            }
            Node::Enter(body) => self.scalar(body, &Scalar::Unit, fuel)?,
            Node::Send { .. } => unreachable!("send in a direct region"),
        })
    }

    #[cold]
    fn literal(&self, i: usize) -> Result<Scalar, Fault> {
        let Op::Lit(ref w) = self.source[i] else {
            unreachable!()
        };
        Scalar::pack(V::Leaf(w.clone())).ok_or(Fault::Stuck)
    }
}

impl Scalar {
    #[inline]
    pub(super) fn binary(op: Primitive, a: Self, b: Self) -> Result<Self, Fault> {
        if let (Scalar::Small(x), Scalar::Small(y)) = (&a, &b)
            && let Some(result) = source::checked(op, *x, *y)
        {
            Ok(match result {
                source::Checked::Num(n) => Scalar::Small(n),
                source::Checked::Bit(b) => Scalar::Bit(b),
            })
        } else {
            Scalar::general(op, a, b)
        }
    }

    #[cold]
    fn general(op: Primitive, a: Self, b: Self) -> Result<Self, Fault> {
        let v = source::general(op, a.unpack(), b.unpack()).map_err(|_| Fault::Stuck)?;
        Scalar::pack(v).ok_or(Fault::Stuck)
    }

    pub(super) fn pack(value: V) -> Option<Self> {
        Some(match value {
            V::Small(n) => Self::Small(n),
            V::Leaf(Word::Scalar(Value::Bit(b))) => Self::Bit(b),
            V::Leaf(Word::Unit) => Self::Unit,
            V::Leaf(w) => Self::Wide(Rc::new(w)),
            _ => return None,
        })
    }

    pub(super) fn unpack(self) -> V {
        match self {
            Self::Small(n) => V::Small(n),
            Self::Bit(b) => V::Leaf(Word::Scalar(Value::Bit(b))),
            Self::Unit => V::Leaf(Word::Unit),
            Self::Wide(w) => V::Leaf(Rc::unwrap_or_clone(w)),
        }
    }
}
