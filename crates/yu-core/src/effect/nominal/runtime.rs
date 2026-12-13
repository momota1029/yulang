//! A linked monomorphic enum function. The header carries no syntax,
//! inference variables, constructor names or source pattern search.
use super::Key;
use crate::{
    fatal::Exit,
    mono::{self, Outcome, Scalar, Value},
};
use serde::{Deserialize, Serialize};
use std::sync::Arc;

#[derive(Debug, Deserialize, Serialize, PartialEq, Eq)]
pub struct Image {
    pub owner: usize,
    pub args: Vec<Scalar>,
    pub tags: Vec<Tag>,
    pub code: mono::Image,
}

#[derive(Debug, Deserialize, Serialize, PartialEq, Eq)]
pub struct Tag {
    pub payload: Option<Scalar>,
    pub route: Route,
}

#[derive(Debug, Deserialize, Serialize, PartialEq, Eq)]
pub enum Route {
    /// Constants take a fixed zero word. Other arms take a frame slot.
    Return {
        input: Option<Field>,
        entry: usize,
    },
    Abort(Arc<[Part]>),
}

#[derive(Debug, Deserialize, Serialize, PartialEq, Eq)]
pub enum Part {
    Text(Arc<str>),
    Value(Field),
}

#[derive(Clone, Copy, Debug, Deserialize, Serialize, PartialEq, Eq)]
pub enum Field {
    Payload,
    Arg(usize),
}

#[derive(Debug)]
pub struct Program {
    owner: usize,
    args: Vec<Scalar>,
    tags: Vec<Tag>,
    code: mono::Program,
}

#[derive(Debug, PartialEq, Eq)]
pub enum LinkError {
    Code(mono::LinkError),
    Slot(usize),
    Entry(usize),
}

impl Image {
    /// Validate the externally stored slot references before exposing
    /// the program. No rechecking of message operands per invocation.
    pub fn link(self) -> Result<Program, LinkError> {
        for (i, tag) in self.tags.iter().enumerate() {
            let kind = |field| {
                match field {
                    Field::Payload => tag.payload,
                    Field::Arg(j) => self.args.get(j).copied(),
                }
                .ok_or(LinkError::Slot(i))
            };
            match &tag.route {
                Route::Abort(parts) => {
                    for part in parts.iter() {
                        if let Part::Value(x) = part {
                            kind(*x)?;
                        }
                    }
                }
                Route::Return { input, entry } => {
                    let expected = input.map(kind).transpose()?.unwrap_or(Scalar::Int);
                    if self
                        .code
                        .entries
                        .get(*entry)
                        .is_none_or(|e| e.parts().1 != expected)
                    {
                        return Err(LinkError::Entry(i));
                    }
                }
            }
        }
        Ok(Program {
            owner: self.owner,
            args: self.args,
            tags: self.tags,
            code: self.code.link().map_err(LinkError::Code)?,
        })
    }
}

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    WrongEnum,
    UnknownTag,
    Payload,
    Arity,
    Argument(usize),
    Machine(Outcome),
}

pub type ResultValue = Result<Exit<Value>, Error>;

impl Program {
    pub fn run(&self, key: Key, payload: Option<&Value>, args: &[Value]) -> ResultValue {
        self.dispatch(key, payload, args, |i, v| self.code.run(i, v, 1))
    }

    fn dispatch(
        &self,
        key: Key,
        payload: Option<&Value>,
        args: &[Value],
        enter: impl FnOnce(usize, Value) -> Outcome,
    ) -> ResultValue {
        if key.owner != self.owner {
            return Err(Error::WrongEnum);
        }
        let tag = self.tags.get(key.tag).ok_or(Error::UnknownTag)?;
        if payload.map(Value::scalar) != tag.payload {
            return Err(Error::Payload);
        }
        if args.len() != self.args.len() {
            return Err(Error::Arity);
        }
        if let Some(i) = args
            .iter()
            .zip(&self.args)
            .position(|(x, a)| x.scalar() != *a)
        {
            return Err(Error::Argument(i));
        }
        let read = |field| match field {
            Field::Payload => payload.expect("linked unary tag"),
            Field::Arg(i) => &args[i],
        };
        match &tag.route {
            Route::Abort(msg) => Ok(Exit::Abort(render(msg, |out, f| {
                use std::fmt::Write;
                match read(f) {
                    Value::Num(n) => write!(out, "{n}").unwrap(),
                    Value::Bit(b) => write!(out, "{b}").unwrap(),
                }
            }))),
            Route::Return { input, entry } => {
                let x = input.map_or_else(|| Value::Num(0.into()), |f| read(f).clone());
                match enter(*entry, x) {
                    Outcome::Ok(value) => Ok(Exit::Return(value)),
                    other => Err(Error::Machine(other)),
                }
            }
        }
    }
}

pub(crate) fn render(msg: &[Part], mut display: impl FnMut(&mut String, Field)) -> Arc<str> {
    if let [Part::Text(text)] = msg {
        return text.clone();
    }
    let mut out = String::new();
    for part in msg {
        match part {
            Part::Text(s) => out.push_str(s),
            Part::Value(f) => display(&mut out, *f),
        }
    }
    out.into()
}

#[cfg(feature = "jit")]
pub struct Jit<'a> {
    program: &'a Program,
    code: Option<mono::jit::Jit<'a>>,
}

#[cfg(feature = "jit")]
impl Program {
    pub fn jit(&self) -> Result<Jit<'_>, mono::jit::Error> {
        // A total non-returning function has no scalar machine code.
        let returns = self
            .tags
            .iter()
            .any(|t| matches!(t.route, Route::Return { .. }));
        let code = returns.then(|| self.code.jit()).transpose()?;
        Ok(Jit {
            program: self,
            code,
        })
    }
}

#[cfg(feature = "jit")]
impl Jit<'_> {
    pub fn run(&self, key: Key, payload: Option<&Value>, args: &[Value]) -> ResultValue {
        self.program.dispatch(key, payload, args, |i, x| {
            self.code.as_ref().expect("returning arm").run(i, x, 1)
        })
    }
}
