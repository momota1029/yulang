//! A bounded projection of a checked numeric entry. Number the
//! results once, including joins and the results of inlined calls.
//! An entry that needs more space keeps the general word interpreter.
use super::*;
mod lower;

#[derive(Debug)]
pub(super) struct Plan {
    ops: Box<[Op]>,
    pub outputs: Box<[u8]>,
    pub tuple: bool,
}

#[derive(Debug, Clone, Copy)]
enum Op {
    Literal(u8, u64),
    Binary(u8, Arithmetic, u8, u8),
    Unless(u8, u16),
    Jump(u16),
    Copy(u8, u8),
    Call(bool),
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
