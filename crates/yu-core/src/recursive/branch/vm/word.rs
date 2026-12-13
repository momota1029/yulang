//! Fresh.WordMachine and Fresh.WordProgram. A script either starts with
//! prepared scalar code or uses the general VM for its entire execution.
//! There is no restart after an observable action.
use super::{Outcome, Program, Step, Value};
use crate::{
    fatal::Exit,
    interval::Base,
    recursive::branch::{Entry, Image, Op, STRIDE, SWITCH},
};
use num_traits::ToPrimitive;
use std::sync::Arc;

mod prepare;
mod run;

pub(crate) struct WordPlan {
    bodies: Vec<Vec<Cmd>>,
}

#[derive(Clone)]
enum Word {
    Small(i64),
    Bit(bool),
    Boxed(Arc<Value>),
}

enum Source {
    Cell(usize),
    Local(usize),
    Literal(Word),
}

enum Cmd {
    Get(Source),
    Pair(Source, Source, Op),
    Op(Op),
    Invoke { slot: usize, tail: bool },
    Jump(usize),
    Unless(usize),
    Cast(Base),
    Display,
    Stop,
    Return,
}

enum Fault {
    Invalid,
    Timeout,
    Abort(Arc<str>),
}

impl Word {
    fn pack(v: Value) -> Self {
        match &v {
            Value::Num(n) => match n.to_i64() {
                Some(i) => Self::Small(i),
                None => Self::Boxed(Arc::new(v)),
            },
            Value::Bit(b) => Self::Bit(*b),
            _ => Self::Boxed(Arc::new(v)),
        }
    }

    fn unpack(self) -> Value {
        match self {
            Self::Small(n) => Value::Num(n.into()),
            Self::Bit(b) => Value::Bit(b),
            Self::Boxed(v) => Arc::unwrap_or_clone(v),
        }
    }

    fn kind(&self) -> Base {
        match self {
            Self::Small(_) => Base::Int,
            Self::Bit(_) => Base::Bool,
            Self::Boxed(v) => v.kind(),
        }
    }

    fn test(&self) -> Result<bool, Fault> {
        match self {
            Self::Bit(b) => Ok(*b),
            _ => Err(Fault::Invalid),
        }
    }

    #[inline]
    fn apply(op: Op, x: Self, y: Self) -> Result<Self, Fault> {
        if let (Self::Small(a), Self::Small(b)) = (&x, &y) {
            let n = match op {
                Op::Add => a.checked_add(*b),
                Op::Sub => a.checked_sub(*b),
                Op::Mul => a.checked_mul(*b),
                Op::Eq => return Ok(Self::Bit(a == b)),
                Op::Less => return Ok(Self::Bit(a < b)),
                Op::Greater => return Ok(Self::Bit(a > b)),
                _ => None,
            };
            if let Some(n) = n {
                return Ok(Self::Small(n));
            }
        }
        Self::general(op, x, y)
    }

    fn general(op: Op, x: Self, y: Self) -> Result<Self, Fault> {
        match op.apply(x.unpack(), y.unpack()).ok_or(Fault::Invalid)? {
            Exit::Return(v) => Ok(Self::pack(v)),
            Exit::Abort(msg) => Err(Fault::Abort(msg)),
        }
    }
}

struct Frame<'a> {
    code: &'a [Cmd],
    entry: &'a Entry,
    pc: usize,
    base: usize,
    depth: usize,
}

struct Machine<'a> {
    plan: &'a WordPlan,
    image: &'a Image,
    cells: Vec<Word>,
    stack: Vec<Word>,
    frames: Vec<Frame<'a>>,
}

impl WordPlan {
    pub(crate) fn run(
        &self,
        program: &Program,
        steps: Option<&[Step]>,
        depth: usize,
        visible: impl Fn(usize) -> bool,
        mut publish: impl FnMut(usize, &Value) -> Option<()>,
    ) -> Option<Exit<Outcome>> {
        if depth == 0 {
            return Some(Exit::Return(Outcome::Timeout));
        }
        let image = program.image();
        let mut vm = Machine {
            plan: self,
            image,
            cells: vec![Word::Bit(false); image.initializers],
            stack: Vec::new(),
            frames: Vec::new(),
        };
        let mut emit = |i, v: &Word| {
            if visible(i) {
                publish(i, &v.clone().unpack())?;
            }
            Some(())
        };
        match vm.start(steps, depth, &mut emit) {
            Ok(v) => Some(Exit::Return(Outcome::Value(v.unpack()))),
            Err(Fault::Timeout) => Some(Exit::Return(Outcome::Timeout)),
            Err(Fault::Abort(msg)) => Some(Exit::Abort(msg)),
            Err(Fault::Invalid) => None,
        }
    }
}

impl Machine<'_> {
    fn start(
        &mut self,
        steps: Option<&[Step]>,
        depth: usize,
        emit: &mut impl FnMut(usize, &Word) -> Option<()>,
    ) -> Result<Word, Fault> {
        let first = self.image.public();
        let Some(steps) = steps else {
            for i in 0..self.image.initializers {
                let v = self.eval(first + i, depth)?;
                emit(i, &v).ok_or(Fault::Invalid)?;
                self.cells[i] = v;
            }
            return self.eval(0, depth);
        };
        let mut pc = 0;
        while let Some(step) = steps.get(pc) {
            pc += 1;
            match *step {
                Step::Eval(i) => {
                    let v = self.eval(first + i, depth)?;
                    emit(i, &v).ok_or(Fault::Invalid)?;
                    self.cells[i] = v;
                }
                Step::Set { to, from } => {
                    let v = &self.cells[from];
                    let dst = self
                        .image
                        .entry(first + to, Base::Bool)
                        .ok_or(Fault::Invalid)?;
                    if !dst.returns.contains(v.kind()) {
                        return Err(Fault::Invalid);
                    }
                    self.cells[to] = v.clone();
                }
                Step::Unless { test, target } => {
                    if !self.cells[test].test()? {
                        pc = target;
                    }
                }
                Step::Jump(to) => pc = to,
                _ => return Err(Fault::Invalid),
            }
        }
        if pc != steps.len() {
            return Err(Fault::Invalid);
        }
        Ok(Word::Bit(false))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use num_bigint::BigInt;

    #[test]
    fn checked_arithmetic_matches_exact_primitives_on_both_boundaries() {
        let lo = BigInt::from(i64::MIN);
        let hi = BigInt::from(i64::MAX);
        let numbers = [
            &lo - 1,
            lo.clone(),
            lo + 1,
            (-2).into(),
            (-1).into(),
            0.into(),
            1.into(),
            2.into(),
            &hi - 1,
            hi.clone(),
            hi + 1,
        ]
        .map(Value::Num);
        for x in &numbers {
            for y in &numbers {
                for op in [
                    Op::Add,
                    Op::Sub,
                    Op::Mul,
                    Op::Less,
                    Op::Greater,
                    Op::Eq,
                    Op::Div,
                ] {
                    let got = match Word::apply(op, Word::pack(x.clone()), Word::pack(y.clone())) {
                        Ok(v) => Exit::Return(v.unpack()),
                        Err(Fault::Abort(msg)) => Exit::Abort(msg),
                        _ => panic!("rejected {x} {op:?} {y}"),
                    };
                    assert_eq!(Some(got), op.apply(x.clone(), y.clone()), "{x} {op:?} {y}");
                }
            }
        }
    }

    #[test]
    fn wide_result_can_narrow_again() {
        let Ok(big) = Word::apply(Op::Sub, Word::Small(i64::MIN), Word::Small(1)) else {
            panic!("unexpected failure")
        };
        assert!(matches!(big, Word::Boxed(_)));
        assert!(matches!(
            Word::apply(Op::Add, big, Word::Small(1)),
            Ok(Word::Small(i64::MIN))
        ));
    }
}
