//! Closed elimination of a resolved nominal enum. The declaration fixes
//! the parameter slots shared by its constructors. A successful compile
//! leaves direct destinations in the code and drops the declaration.
use super::{
    Instr,
    call::{Compiled, Factory},
    infer::{self, Summary},
};
use serde::Deserialize;

mod compile;
mod run;
pub mod runtime;
#[cfg(feature = "syntax")]
pub mod syntax;
pub use run::{Pause, ResultStep};

#[derive(Debug, Deserialize)]
pub struct Source {
    pub decl: Decl,
    pub subject: Subject,
    pub rows: Vec<Arm>,
}

#[derive(Debug, Deserialize)]
pub struct Decl {
    pub owner: usize,
    pub arity: usize,
    pub layout: Vec<Option<usize>>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Deserialize)]
pub struct Key {
    pub owner: usize,
    pub tag: usize,
}

#[derive(Debug, Deserialize)]
pub enum Subject {
    Null(Key),
    Data(Key, Instr),
    Fn(Key, Box<Factory>),
    Branch(Instr, Box<Subject>, Box<Subject>),
}

#[derive(Debug, Deserialize)]
pub struct Arm {
    pub key: Key,
    pub body: Body,
}

#[derive(Debug, Deserialize)]
pub enum Body {
    Ignore(Instr),
    Read(Instr),
    Call(Instr),
}

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    InvalidParameter(usize),
    Unknown(Key),
    Missing(Key),
    Arity(Key),
    ExpectedData(Key),
    ExpectedFunction(Key),
    Term(infer::Error),
}

impl From<infer::Error> for Error {
    fn from(err: infer::Error) -> Self {
        Self::Term(err)
    }
}

pub struct Program {
    code: Vec<Code>,
    arms: Vec<Body>,
    summary: Summary,
}

enum Code {
    Null(usize),
    Data(Instr, usize),
    Fn(Box<Compiled>, usize),
    // The true branch follows this instruction. The false branch
    // starts after the entire true subtree.
    Test(Instr, usize),
}

impl Program {
    pub fn summary(&self) -> &Summary {
        &self.summary
    }
}
