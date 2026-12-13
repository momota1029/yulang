//! Interval inference and stack code for branching unary functions.
//! See Fresh.Interval.UnionFlow. Each function has a separate argument,
//! followed by its ordered value bindings. A read names a frame slot.
use crate::interval::Base;
use num_bigint::BigInt;
use std::{fmt, sync::Arc};

mod compile;
mod infer;
mod vm;

pub use infer::{Signature, Union};
pub use vm::Outcome;

pub struct Function {
    pub bindings: Vec<Expr>,
    pub body: Expr,
}

#[derive(Debug)]
pub enum Expr {
    Literal(Value),
    Read(usize),
    Call(usize, Box<Expr>),
    Binary(Op, Box<Expr>, Box<Expr>),
    Branch(Box<Expr>, Box<Expr>, Box<Expr>),
    Display(Box<Expr>),
    Abort(Box<Expr>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Value {
    Num(BigInt),
    Bit(bool),
    Text(Arc<str>),
}

#[derive(Debug, Clone, Copy)]
pub enum Op {
    Add,
    Sub,
    Eq,
    Append,
}

#[derive(Debug)]
pub struct Program {
    code: Vec<Vec<Instruction>>,
    signatures: Vec<Signature>,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    MissingTarget(usize),
    Unbound(usize),
    Inconsistent,
}

#[derive(Debug, PartialEq, Eq)]
pub struct Diagnostic {
    pub function: usize,
    pub error: Error,
}

impl Program {
    pub fn compile(functions: Vec<Function>) -> Result<Self, Diagnostic> {
        compile::compile(functions)
    }

    pub fn signature(&self, i: usize) -> Option<Signature> {
        self.signatures.get(i).copied()
    }
}

impl Value {
    pub fn kind(&self) -> Base {
        match self {
            Self::Num(_) => Base::Int,
            Self::Bit(_) => Base::Bool,
            Self::Text(_) => Base::Str,
        }
    }
}

impl fmt::Display for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Num(n) => n.fmt(f),
            Self::Bit(b) => b.fmt(f),
            Self::Text(s) => s.fmt(f),
        }
    }
}

#[derive(Debug)]
enum Instruction {
    Push(Value),
    Load(usize),
    Invoke(usize),
    Op(Op),
    JumpUnless(usize),
    Jump(usize),
    Display,
    Stop,
    Return,
}
