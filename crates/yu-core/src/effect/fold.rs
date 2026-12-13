//! Eliminate fully handled straight-line calls (Fresh.Effect.Fold).
//! Keep the symbolic input separate from each typed constant until
//! the export ABI has been selected.
use super::Mark;
use crate::mono::{Code, Entry, Image, Instr, Operand, Scalar};
use std::collections::HashMap;

pub type Table = HashMap<Mark, Arm>;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Source {
    Param,
    Arg,
    Unit,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Arm {
    Wrap(Source, Source),
    Resume(Source),
    Finish(Source),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Atom {
    Input,
    Int(u64),
    Bit(bool),
    Unit,
}

#[derive(Debug, PartialEq, Eq)]
pub struct Outer {
    pub mark: Mark,
    pub payload: Atom,
}

/// The first miss ends this optimization. No prefix can be emitted
/// as a closed function while a forwarded request is outstanding.
pub struct Fold<'a> {
    table: &'a Table,
    state: Option<Atom>,
    previous: Atom,
    ended: Option<Result<Atom, Outer>>,
    visits: usize,
}

impl<'a> Fold<'a> {
    pub fn new(table: &'a Table) -> Self {
        Self {
            table,
            state: Some(Atom::Input),
            previous: Atom::Input,
            ended: None,
            visits: 0,
        }
    }

    pub fn send(&mut self, op: &Mark, arg: Option<Atom>) {
        if self.ended.is_some() {
            return;
        }
        self.visits += 1;
        let payload = arg.unwrap_or(self.previous);
        let Some((state, arm)) = self.state.zip(self.table.get(op)) else {
            self.ended = Some(Err(Outer {
                mark: op.clone(),
                payload,
            }));
            return;
        };
        let get = |x: Source| match x {
            Source::Param => state,
            Source::Arg => payload,
            Source::Unit => Atom::Unit,
        };
        match *arm {
            Arm::Finish(r) => self.ended = Some(Ok(get(r))),
            Arm::Resume(r) => {
                self.state = None;
                self.previous = get(r);
            }
            Arm::Wrap(s, r) => {
                self.state = Some(get(s));
                self.previous = get(r);
            }
        }
    }

    pub fn visits(&self) -> usize {
        self.visits
    }

    pub fn finish(self) -> Result<Atom, Outer> {
        self.ended.unwrap_or(Ok(self.previous))
    }
}

impl Atom {
    /// One value, one return instruction. Unit has no scalar entry.
    pub fn image(self, input: &crate::mono::Value) -> Option<Image> {
        let (body, entry) = self.definition(input.scalar(), 0)?;
        Some(Image {
            code: vec![(0, body)],
            entries: vec![entry],
        })
    }

    /// Place a typed return instruction into an existing scalar group.
    pub(crate) fn definition(self, input: Scalar, label: u64) -> Option<(Code, Entry)> {
        let bit = input == Scalar::Bool;
        let (operand, output_bit) = match self {
            Self::Input => (Operand::Input, bit),
            Self::Int(x) => (Operand::Const(x.into()), false),
            Self::Bit(x) => (Operand::Const(x.into()), true),
            Self::Unit => return None,
        };
        let entry = match (bit, output_bit) {
            (false, false) => Entry::IntInt(label),
            (false, true) => Entry::IntBool(label),
            (true, false) => Entry::BoolInt(label),
            (true, true) => Entry::BoolBool(label),
        };
        Some((Code::One(Instr::Ret(operand)), entry))
    }
}
