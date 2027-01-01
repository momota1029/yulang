//! Operand positions in the small closed stack expressions shared by
//! checking, print images and the VM. Each consumer admits its own leaf
//! instructions. Only accept the exact jump targets and final Return.
use super::{Instruction as I, Op};

pub(super) enum Short<T> {
    Atom(T),
    Binary(T, Op, T),
    Select(T, T, T),
}

impl<T> Short<T> {
    #[inline]
    pub(super) fn read<'a>(code: &'a [I], leaf: impl Fn(&'a I, u32) -> Option<T>) -> Option<Self> {
        Some(match code {
            [x, I::Return] => Self::Atom(leaf(x, 0)?),
            [x, y, I::Op(op), I::Return] => Self::Binary(leaf(x, 0)?, *op, leaf(y, 1)?),
            [test, I::JumpUnless(4), yes, I::Jump(5), no, I::Return] => {
                Self::Select(leaf(test, 0)?, leaf(yes, 2)?, leaf(no, 4)?)
            }
            _ => return None,
        })
    }
}
