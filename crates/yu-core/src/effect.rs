//! First-order case and shallow-handler programs emitted by
//! Fresh.Effect.Branch.Machine.compile. The input already has resolved
//! marks and checked permissions. Run an entry with [Instr::run] and
//! answer an external operation any number of times with [Request::resume].

use serde::{Deserialize, Serialize};
use std::sync::Arc;

pub mod arm;
pub mod call;
pub(crate) mod chain;
pub mod field;
pub mod fold;
pub mod infer;
pub mod logic;
pub mod nominal;
pub(crate) mod stack;
mod vm;

pub use vm::{Outcome, Request};

/// A VM observation and the enclosing computation to resume.
pub enum Interaction<P> {
    Returned(Value),
    Suspended(P),
    Timeout,
    Stuck,
}

#[derive(Debug, Clone, Deserialize, Serialize)]
pub enum Instr {
    Lit(Value),
    Read(usize),
    Seq(Box<Instr>, Box<Instr>),
    Tag(Arc<str>, Box<Instr>),
    Zero(Box<Instr>),
    Send(Mark, bool),
    Resume(usize, u64),
    /// Read the reply from a local, with independent slot and value indices.
    ResumeVar(usize, usize),
    Cases(Box<Instr>, Vec<Arm>),
    Install(Box<Instr>, Vec<Arm>, Vec<Arm>),
}

#[derive(Debug, Clone, Deserialize, Serialize)]
pub struct Arm {
    /// Present on operation arms and absent on value arms.
    pub target: Option<Mark>,
    pub pattern: Pattern,
    pub body: Instr,
    pub guard: Option<Instr>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Deserialize, Serialize)]
pub struct Mark {
    pub parent: u64,
    pub op: u64,
    pub weight: Vec<i64>,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Deserialize, Serialize)]
pub enum Value<I = u64> {
    Int(I),
    Bit(bool),
    Tag(Arc<str>, Arc<Value<I>>),
}

#[derive(Debug, Clone, Deserialize, Serialize)]
pub enum Pattern {
    Bind,
    Bit(bool),
    Tag(String, Box<Pattern>),
    Either(Box<Pattern>, Box<Pattern>),
}

impl Pattern {
    fn pick<'v, I>(&self, x: &'v Value<I>) -> Option<&'v Value<I>> {
        match (self, x) {
            (Self::Bind, _) => Some(x),
            (Self::Bit(b), Value::Bit(c)) if b == c => Some(x),
            (Self::Tag(t, p), Value::Tag(u, v)) if t == u.as_ref() => p.pick(v),
            (Self::Either(l, r), _) => l.pick(x).or_else(|| r.pick(x)),
            _ => None,
        }
    }
}
