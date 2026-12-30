//! A bounded projection of a checked numeric entry. Number the
//! results once, including joins and the results of inlined calls.
//! An entry that needs more space keeps the general word interpreter.
use super::*;
pub(super) use crate::recursive::branch::primitive::FloatMethod;
pub(super) mod inputs;
mod lower;
pub(super) use lower::{loops, specialize, traversal};

/// Only the execution-local numeric stack owns capture-dependent plans.
pub(super) struct Guarded {
    pub inputs: Box<[inputs::Input]>,
    pub code: Plan,
}

#[derive(Debug)]
pub(super) struct Plan {
    pub ops: Box<[Op]>,
    pub outputs: Box<[u8]>,
    pub tuple: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Op {
    Literal(u8, u64),
    Binary(u8, Arithmetic, u8, u8),
    Unless(u8, u16),
    Jump(u16),
    Copy(u8, u8),
    Call(bool),
    // Only emitted by the checked interpreter's mixed numeric plans.
    Integer(u8, i64),
    Bit(u8, bool),
    Not(u8, u8),
    Cast(u8, u8, Base),
    DivideInt(u8, IntegerDivision, u8, u8),
    Math(u8, FloatMethod, u8, u8),
    Stop,
}

// Saturated integer primitives. Ordinary / may construct a rational.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg_attr(not(target_family = "wasm"), derive(Serialize, Deserialize))]
pub(super) enum IntegerDivision {
    Quotient,
    Remainder,
}

impl IntegerDivision {
    pub(super) fn primitive(op: crate::recursive::branch::primitive::Op) -> Option<Self> {
        use crate::recursive::branch::primitive::Op;
        match op {
            Op::IntDiv => Some(Self::Quotient),
            Op::IntMod => Some(Self::Remainder),
            _ => None,
        }
    }

    pub(super) fn checked(self, x: i64, y: i64) -> Option<i64> {
        match self {
            Self::Quotient => x.checked_div(y),
            Self::Remainder => x.checked_rem(y),
        }
    }
}

// A single scratch area per machine. Slots never escape to closures,
// continuations, or another call.
pub(super) const SLOTS: usize = 64;
pub(super) type Slots = [u64; SLOTS];

impl Plan {
    pub(super) fn get<'a>(p: &Program, f: &'a Function) -> Option<&'a Self> {
        f.real
            .get_or_init(|| lower::plan(p, f).map(Box::new))
            .as_deref()
    }

    pub(super) fn evaluate<const TRACE: bool>(&self, values: &mut Slots) -> (usize, usize) {
        let (mut calls, mut tails) = (0, 0);
        let mut pc = 0;
        while let Some(&op) = self.ops.get(pc) {
            pc += 1;
            match op {
                Op::Literal(dst, bits) => values[dst as usize] = bits,
                Op::Binary(dst, op, x, y) => {
                    let a = f64::from_bits(values[x as usize]);
                    let b = f64::from_bits(values[y as usize]);
                    values[dst as usize] = match op.real(a, b) {
                        Value::Float(bits) => bits,
                        Value::Bit(bit) => u64::from(bit),
                        _ => unreachable!("binary64 operation"),
                    };
                }
                Op::Unless(test, to) => {
                    if values[test as usize] == 0 {
                        pc = to as usize;
                    }
                }
                Op::Jump(to) => pc = to as usize,
                Op::Copy(dst, src) => values[dst as usize] = values[src as usize],
                Op::Integer(..)
                | Op::Bit(..)
                | Op::Not(..)
                | Op::Cast(..)
                | Op::DivideInt(..)
                | Op::Math(..)
                | Op::Stop => {
                    unreachable!("mixed plan in binary64 evaluation")
                }
                Op::Call(tail) => {
                    if TRACE {
                        calls += 1;
                        tails += usize::from(tail);
                    }
                }
            }
        }
        (calls, tails)
    }
}
