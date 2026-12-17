//! Addressed interpreter of `Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode`.
//! Each term stores its children before their parent in one immutable array.
//! Its variable operands index the runtime environment, not the code array.

mod call;
mod control;
mod data;
mod decode;
mod dispatch;
mod machine;
#[cfg(test)]
pub(crate) mod measure;
mod shared;
mod tags;
#[cfg(test)]
mod tests;

pub use data::{Feed, Item, Job, Pulse, Request, State};
pub use dispatch::Occurrence;
pub use machine::Runtime;

use super::call::Permission;
use crate::recursive::branch::Value;

/// (Effect parent, operation).
pub type Key = (u64, u64);

/// Unit has its own tag. All other payloads reuse the native scalar words,
/// including lossless binary64 bits and exact rational numbers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Word {
    Scalar(Value),
    Unit,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Boundary {
    Protect(usize, Permission),
    Release(usize, Permission),
}

/// The operands of each constructor follow `Byte.Op` in ArrowByteCode.lean.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Op {
    Var(usize),
    Lit(Word),
    Lam(usize),
    App(usize, usize),
    LetE(usize, usize),
    Branch(usize, usize, usize),
    Pair(usize, usize),
    Fst(usize),
    Snd(usize),
    EmptyRecord,
    Record(usize, usize, usize),
    Field(usize, usize),
    Variant(usize, usize),
    Request(Key, usize),
    Boundary(Boundary, usize),
    Handler(Key, usize, usize, usize),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CodeError {
    Empty,
    Forward { parent: usize, child: usize },
}

/// A checked term. The root is the final cell. Backward edges also allow
/// sharing a subexpression with more than one parent.
#[derive(Debug)]
pub struct Term(Box<[Op]>);

impl Term {
    pub fn new(cells: Vec<Op>) -> Result<Self, CodeError> {
        if cells.is_empty() {
            return Err(CodeError::Empty);
        }
        for (parent, op) in cells.iter().enumerate() {
            op.validate(parent)?;
        }
        Ok(Self(cells.into_boxed_slice()))
    }

    pub fn cells(&self) -> &[Op] {
        &self.0
    }
}

impl Op {
    fn validate(&self, parent: usize) -> Result<(), CodeError> {
        let check = |child: usize| {
            if child < parent {
                Ok(())
            } else {
                Err(CodeError::Forward { parent, child })
            }
        };
        match *self {
            Self::Lit(_) | Self::Var(_) | Self::EmptyRecord => Ok(()),
            Self::Lam(x)
            | Self::Fst(x)
            | Self::Snd(x)
            | Self::Field(_, x)
            | Self::Variant(_, x)
            | Self::Request(_, x)
            | Self::Boundary(_, x) => check(x),
            Self::App(x, y) | Self::LetE(x, y) | Self::Pair(x, y) | Self::Record(_, x, y) => {
                check(x)?;
                check(y)
            }
            Self::Branch(x, y, z) | Self::Handler(_, x, y, z) => {
                check(x)?;
                check(y)?;
                check(z)
            }
        }
    }
}

/// Index zero is the final body. Each prepended recursive group adds an
/// entry at the back. Fetching a group advances to the preceding index.
#[derive(Debug)]
pub struct Program(Vec<Term>);

impl Program {
    pub fn new(body: Term) -> Self {
        Self(vec![body])
    }

    pub fn group(mut self, rhs: Term) -> Self {
        self.0.push(rhs);
        self
    }

    pub fn entries(&self) -> &[Term] {
        &self.0
    }
}
