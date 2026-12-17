//! Addressed interpreter of `Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode`.
//! Each term stores its children before their parent in one immutable array.
//! Its variable operands index the runtime environment, not the code array.

mod call;
mod control;
mod data;
mod decode;
mod dispatch;
#[cfg(test)]
mod higher;
mod machine;
#[cfg(test)]
pub(crate) mod measure;
mod shared;
mod tags;
#[cfg(test)]
mod tests;

pub use data::{Feed, Item, Job, Pulse, Request, State};
pub use decode::Op;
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
    pub fn cells(&self) -> &[Op] {
        &self.0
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
