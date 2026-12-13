//! Postfix handler format from UnionHandlerTape. Stream one token per
//! instruction or arm, with no nested arrays for subexpressions.
use crate::effect::{Arm, Instr, Mark, Pattern, Value};
use serde::{
    Deserialize, Deserializer, Serialize, Serializer,
    de::{self, MapAccess, SeqAccess, Visitor, value::MapAccessDeserializer},
    ser::SerializeSeq,
};
use std::{fmt, sync::Arc};

#[derive(Serialize, Deserialize)]
enum Token<M, V, P, S> {
    Lit(V),
    Read(usize),
    Seq,
    Tag(S),
    Zero,
    Send(M, bool),
    Resume(usize, u64),
    ResumeVar(usize, usize),
    Cases(bool),
    Install(bool, bool),
    Arm(Option<M>, P, bool, bool),
}

type Owned = Token<Mark, Value, Pattern, Arc<str>>;
type Borrowed<'a> = Token<&'a Mark, &'a Value, &'a Pattern, &'a str>;

enum Work<'a> {
    Visit(&'a Instr),
    Arms(&'a [Arm]),
    Emit(Borrowed<'a>),
}

pub(super) fn serialize<S: Serializer>(code: &Instr, serializer: S) -> Result<S::Ok, S::Error> {
    use Work::*;
    let mut output = serializer.serialize_seq(None)?;
    let mut pending = vec![Visit(code)];
    while let Some(job) = pending.pop() {
        let token: Borrowed = match job {
            Emit(t) => t,
            Arms(arms) => {
                // LIFO visits the last arm first. A set final bit consumes
                // the table tail built by all the arms after this one.
                for (i, arm) in arms.iter().enumerate() {
                    pending.push(Emit(Token::Arm(
                        arm.target.as_ref(),
                        &arm.pattern,
                        arm.guard.is_some(),
                        i + 1 < arms.len(),
                    )));
                    if let Some(test) = &arm.guard {
                        pending.push(Visit(test));
                    }
                    pending.push(Visit(&arm.body));
                }
                continue;
            }
            Visit(code) => match code {
                Instr::Lit(v) => Token::Lit(v),
                Instr::Read(i) => Token::Read(*i),
                Instr::Send(m, b) => Token::Send(m, *b),
                Instr::Resume(i, r) => Token::Resume(*i, *r),
                Instr::ResumeVar(i, j) => Token::ResumeVar(*i, *j),
                Instr::Seq(x, y) => {
                    pending.extend([Emit(Token::Seq), Visit(y), Visit(x)]);
                    continue;
                }
                Instr::Tag(k, x) => {
                    pending.extend([Emit(Token::Tag(k)), Visit(x)]);
                    continue;
                }
                Instr::Zero(x) => {
                    pending.extend([Emit(Token::Zero), Visit(x)]);
                    continue;
                }
                Instr::Cases(x, arms) => {
                    pending.extend([Emit(Token::Cases(!arms.is_empty())), Arms(arms), Visit(x)]);
                    continue;
                }
                Instr::Install(x, ops, vals) => {
                    pending.extend([
                        Emit(Token::Install(!ops.is_empty(), !vals.is_empty())),
                        Arms(vals),
                        Arms(ops),
                        Visit(x),
                    ]);
                    continue;
                }
            },
        };
        output.serialize_element(&token)?;
    }
    output.end()
}

pub(super) fn deserialize<'de, D: Deserializer<'de>>(de: D) -> Result<Instr, D::Error> {
    de.deserialize_any(Reader)
}

struct Reader;

impl<'de> Visitor<'de> for Reader {
    type Value = Instr;
    fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("one closed handler expression")
    }

    fn visit_seq<A: SeqAccess<'de>>(self, mut seq: A) -> Result<Instr, A::Error> {
        let mut stack = Stack::default();
        while let Some(t) = seq.next_element::<Owned>()? {
            stack
                .step(t)
                .ok_or_else(|| de::Error::custom("invalid handler operand"))?;
        }
        match stack.expr() {
            Some(x) if stack.0.is_empty() => Ok(x),
            _ => Err(de::Error::custom("expected one handler result")),
        }
    }

    // Previously emitted images have a nested externally tagged Instr.
    // The same type and residual checks run on either representation.
    fn visit_map<A: MapAccess<'de>>(self, map: A) -> Result<Instr, A::Error> {
        Instr::deserialize(MapAccessDeserializer::new(map))
    }
}

enum Item {
    Expr(Instr),
    Rows(Vec<Arm>),
}

#[derive(Default)]
struct Stack(Vec<Item>);

impl Stack {
    fn expr(&mut self) -> Option<Instr> {
        match self.0.pop()? {
            Item::Expr(x) => Some(x),
            _ => None,
        }
    }

    fn rows(&mut self, present: bool) -> Option<Vec<Arm>> {
        if !present {
            return Some(vec![]);
        }
        match self.0.pop()? {
            Item::Rows(xs) => Some(xs),
            _ => None,
        }
    }

    fn table(&mut self, present: bool) -> Option<Vec<Arm>> {
        let mut xs = self.rows(present)?;
        xs.reverse();
        Some(xs)
    }

    fn step(&mut self, t: Owned) -> Option<()> {
        let code = match t {
            Token::Lit(v) => Instr::Lit(v),
            Token::Read(i) => Instr::Read(i),
            Token::Send(m, b) => Instr::Send(m, b),
            Token::Resume(i, r) => Instr::Resume(i, r),
            Token::ResumeVar(i, j) => Instr::ResumeVar(i, j),
            Token::Seq => {
                let y = self.expr()?;
                Instr::Seq(Box::new(self.expr()?), Box::new(y))
            }
            Token::Tag(k) => Instr::Tag(k, Box::new(self.expr()?)),
            Token::Zero => Instr::Zero(Box::new(self.expr()?)),
            Token::Cases(has) => {
                let rows = self.table(has)?;
                Instr::Cases(Box::new(self.expr()?), rows)
            }
            Token::Install(ops, values) => {
                let vals = self.table(values)?;
                let ops = self.table(ops)?;
                Instr::Install(Box::new(self.expr()?), ops, vals)
            }
            Token::Arm(target, pattern, guarded, more) => {
                let guard = if guarded { Some(self.expr()?) } else { None };
                let body = self.expr()?;
                let mut rows = self.rows(more)?;
                rows.push(Arm {
                    target,
                    pattern,
                    body,
                    guard,
                });
                self.0.push(Item::Rows(rows));
                return Some(());
            }
        };
        self.0.push(Item::Expr(code));
        Some(())
    }
}
