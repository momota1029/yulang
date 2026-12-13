//! Intern one frame and the id of its outer stack. Equal suffixes are
//! shared across calls. Only a terminal computation materializes the
//! chain, inside the selected handlers and in the order of return.
use super::{
    Action, Cause, Data, Diagnostic, Draft, Instr, Node, Pending, Value, error, unsupported,
};
use crate::effect::{Arm, Mark, Pattern};
use std::collections::HashMap;

#[derive(Clone, Eq, PartialEq, Hash)]
enum Frame {
    Zero,
    Next(Mark, bool),
    Cases(ArmBody, ArmBody),
}

#[derive(Clone, Eq, PartialEq, Hash)]
enum ArmBody {
    Literal(Data),
    Send(Mark, bool),
}

impl ArmBody {
    fn read(x: &Draft) -> Option<Self> {
        match x {
            Draft::Literal(v) => literal(v).map(Self::Literal),
            Draft::Action(a) if let Pending::Local(act, _) = a.as_ref() => {
                let Instr::Send(m, b) = act.code() else {
                    return None;
                };
                Some(Self::Send(m.clone(), *b))
            }
            _ => None,
        }
    }

    fn arm(&self, flag: bool) -> Arm {
        let body = match self {
            Self::Literal(v) => Instr::Lit(v.clone()),
            Self::Send(m, b) => Instr::Send(m.clone(), *b),
        };
        Arm {
            target: None,
            pattern: Pattern::Bit(flag),
            body,
            guard: None,
        }
    }
}

pub(super) fn literal(v: &Value) -> Option<Data> {
    match v {
        Value::Num(n) => Some(Data::Int(n.try_into().ok()?)),
        Value::Bit(b) => Some(Data::Bit(*b)),
        Value::Text(_) | Value::Rat(_) | Value::Float(_) => None,
    }
}

#[derive(Default)]
pub(super) struct Stacks {
    index: HashMap<(Frame, usize), usize>,
    entries: Vec<(Frame, usize)>,
}

impl Stacks {
    fn push(&mut self, frame: Frame, outer: usize) -> usize {
        *self.index.entry((frame, outer)).or_insert_with_key(|key| {
            self.entries.push(key.clone());
            self.entries.len()
        })
    }

    pub fn zero(&mut self, outer: usize) -> usize {
        self.push(Frame::Zero, outer)
    }

    pub fn sequence(&mut self, sends: &[(Mark, bool)], outer: usize) -> usize {
        sends.iter().rev().fold(outer, |rest, (m, b)| {
            self.push(Frame::Next(m.clone(), *b), rest)
        })
    }

    pub fn cases(
        &mut self,
        a: &Draft,
        b: &Draft,
        outer: usize,
        site: &Node,
    ) -> Result<usize, Diagnostic> {
        let yes = ArmBody::read(a).ok_or_else(|| unsupported(site))?;
        let no = ArmBody::read(b).ok_or_else(|| unsupported(site))?;
        Ok(self.push(Frame::Cases(yes, no), outer))
    }

    pub fn apply(
        &self,
        base: &Action,
        mut stack: usize,
        site: &Node,
    ) -> Result<Action, Diagnostic> {
        if stack == 0 {
            return Ok(base.clone());
        }
        let mut code = base.code().clone();
        while stack != 0 {
            let (f, outer) = &self.entries[stack - 1];
            code = match f {
                Frame::Zero => Instr::Zero(Box::new(code)),
                Frame::Next(m, b) => {
                    Instr::Seq(Box::new(code), Box::new(Instr::Send(m.clone(), *b)))
                }
                Frame::Cases(a, b) => Instr::Cases(Box::new(code), vec![a.arm(true), b.arm(false)]),
            };
            stack = *outer;
        }
        // The base action's permissions have already been checked. The
        // new frames introduce no handlers. Recheck the composed value
        // domains once, including the input to each zero test.
        Action::new(code, &|_, _| true).map_err(|_| error(site, Cause::InconsistentTypes))
    }
}
