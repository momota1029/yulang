//! First-order integer code and typed entry points from Lean's `Fresh.Mono`.
//! [`Program::link`] resolves labels once. [`Program::run`] takes the index
//! of an entry in the original entry list.

use num_bigint::BigInt;
use serde::{Deserialize, Serialize};

pub mod assemble;
pub mod client;
pub mod direct;
pub mod infer;
#[cfg(feature = "jit")]
pub mod jit;
mod link;
pub mod predict;
pub mod search;
#[cfg(test)]
mod tests;
mod two_pass;
mod vm;

/// Finite output of Fresh.Mono.Program.image, prior to relocation.
/// Integer operands are decimal strings, labels are unsigned 64-bit numbers.
#[derive(Debug, Deserialize, Serialize, PartialEq, Eq)]
pub struct Image {
    pub code: Vec<(u64, Code)>,
    pub entries: Vec<Entry>,
}

impl Image {
    pub fn link(self) -> Result<Program, LinkError> {
        Program::link(self.code, self.entries)
    }
}

/// A closed table of functions and their exported calling conventions.
#[derive(Debug)]
pub struct Program {
    code: Vec<Block>,
    entries: Vec<Export>,
}

#[derive(Clone, Debug, Deserialize, Serialize, PartialEq, Eq)]
pub enum Code {
    One(Instr),
    IfZero(Instr, Instr),
}

#[derive(Clone, Debug, Deserialize, Serialize, PartialEq, Eq)]
pub enum Instr {
    Ret(Operand),
    Call(u64, Operand),
    /// Call the first target, then pass its result to the second.
    Chain(u64, u64, Operand),
}

#[derive(Clone, Debug, Deserialize, Serialize, PartialEq, Eq)]
pub enum Operand {
    Input,
    Const(#[serde(deserialize_with = "decimal", serialize_with = "write_decimal")] BigInt),
    Pred,
}

/// Each variant names the input type followed by the output type.
#[derive(Clone, Copy, Debug, Deserialize, Serialize, PartialEq, Eq)]
pub enum Entry {
    IntInt(u64),
    IntBool(u64),
    BoolInt(u64),
    BoolBool(u64),
}

impl Entry {
    pub(crate) fn parts(self) -> (u64, Scalar, Scalar) {
        use Scalar::{Bool, Int};
        match self {
            Self::IntInt(i) => (i, Int, Int),
            Self::IntBool(i) => (i, Int, Bool),
            Self::BoolInt(i) => (i, Bool, Int),
            Self::BoolBool(i) => (i, Bool, Bool),
        }
    }
}

#[derive(Clone, Debug, Deserialize, Serialize, PartialEq, Eq)]
pub enum Value {
    Num(#[serde(deserialize_with = "decimal", serialize_with = "write_decimal")] BigInt),
    Bit(bool),
}

impl Value {
    pub(crate) fn scalar(&self) -> Scalar {
        match self {
            Self::Num(_) => Scalar::Int,
            Self::Bit(_) => Scalar::Bool,
        }
    }
}

#[derive(Clone, Debug, Deserialize, PartialEq, Eq)]
pub enum Outcome {
    Ok(Value),
    Timeout,
    Stuck,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LinkError {
    DuplicateLabel(u64),
    MissingLabel { caller: u64, target: u64 },
    MissingEntry { entry: usize, target: u64 },
}

// Internal targets are indices into Program.code. Only the linker
// constructs these, so execution needs no label map.
#[derive(Debug)]
enum Block {
    One(Arm),
    IfZero(Arm, Arm),
}

#[derive(Debug)]
struct Arm {
    operand: Operand,
    jump: Jump,
}

#[derive(Debug, Clone, Copy)]
enum Jump {
    Ret,
    Call(usize),
    Chain(usize, usize),
}

#[derive(Debug)]
struct Export {
    pc: usize,
    input: Scalar,
    output: Scalar,
}

#[derive(Clone, Copy, Debug, Deserialize, Serialize, PartialEq, Eq, Hash)]
pub enum Scalar {
    Int,
    Bool,
}

pub(crate) fn decimal<'de, D: serde::Deserializer<'de>>(de: D) -> Result<BigInt, D::Error> {
    let digits = std::borrow::Cow::<'de, str>::deserialize(de)?;
    digits.parse().map_err(serde::de::Error::custom)
}

pub(crate) fn write_decimal<S: serde::Serializer>(n: &BigInt, out: S) -> Result<S::Ok, S::Error> {
    out.collect_str(n)
}
