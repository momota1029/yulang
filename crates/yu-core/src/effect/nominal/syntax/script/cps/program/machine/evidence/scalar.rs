//! A route and its return suffix run the same instructions with either
//! copyable words or exact integer values. Only the wide path owns bigints.
use super::*;
use direct::Word;

pub(super) trait Cell: Clone {
    fn is_integer_cell(&self) -> bool;
    fn lift(v: Word) -> Self;
    fn expand(self) -> V;
    fn truth(self) -> Option<bool>;
    fn combine(self, op: Arithmetic, rhs: Self) -> Option<Self>;
    fn allow_thunk(code: &[Instr]) -> bool;
}

impl Cell for Word {
    fn is_integer_cell(&self) -> bool {
        matches!(self, Self::Int(_))
    }
    fn lift(v: Word) -> Self {
        v
    }
    fn expand(self) -> V {
        self.expand()
    }
    fn truth(self) -> Option<bool> {
        match self {
            Self::Bit(b) => Some(b),
            _ => None,
        }
    }
    fn combine(self, op: Arithmetic, rhs: Self) -> Option<Self> {
        self.binary(op, rhs)
    }
    fn allow_thunk(_: &[Instr]) -> bool {
        true
    }
}

impl Cell for V {
    fn is_integer_cell(&self) -> bool {
        matches!(self, Self::Small(_))
            || matches!(self, Self::Scalar(n) if matches!(n.as_ref(), Value::Num(_)))
    }
    fn lift(v: Word) -> Self {
        v.expand()
    }
    fn expand(self) -> V {
        self
    }
    fn truth(self) -> Option<bool> {
        self.bit().ok()
    }
    fn combine(self, op: Arithmetic, rhs: Self) -> Option<Self> {
        // A speculative exit can scale by a word but cannot repeatedly
        // square a large integer. Keep division in the ordinary VM.
        if !self.is_integer_cell()
            || !rhs.is_integer_cell()
            || matches!(op, Arithmetic::Div)
            || matches!(op, Arithmetic::Mul)
                && !matches!(self, Self::Small(_))
                && !matches!(rhs, Self::Small(_))
        {
            return None;
        }
        value::binary(op, self, rhs).ok()
    }
    fn allow_thunk(code: &[Instr]) -> bool {
        // Avoid speculatively evaluating an arbitrary chain of squares.
        code.iter().all(|op| match op {
            Instr::Binary(_, Arithmetic::Mul, x, y) => {
                matches!(x, Src::Small(_)) || matches!(y, Src::Small(_))
            }
            Instr::Binary(_, Arithmetic::Div, ..) => false,
            _ => true,
        })
    }
}
