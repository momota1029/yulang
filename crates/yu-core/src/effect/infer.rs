//! Closed specialization of the Branch rules. Keep values and marked
//! occurrences as sets. The resolution pass supplies the permission
//! of each lexical Install, including handlers in unreachable arms.
use super::{Arm, Instr, Mark, Pattern, Value};
use serde::Deserialize;
use std::{borrow::Cow, collections::HashSet, sync::Arc};

pub type Point = Value<()>;
pub type Domain = HashSet<Point>;
pub type Row = HashSet<Mark>;

#[derive(Debug, Default, Clone, PartialEq, Eq, Deserialize)]
pub struct Summary {
    pub values: Domain,
    pub row: Row,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    Unbound(usize),
    MissingContinuation(usize),
    ExpectedInteger,
    ExpectedBoolean,
    Uncovered(Point),
    BadArm,
    Denied(u64),
}

impl Instr {
    /// Operands and operation marks have already been resolved. The
    /// callback receives the enclosing Install and requested parent.
    pub fn infer(&self, allows: &dyn Fn(&Instr, u64) -> bool) -> Result<Summary, Error> {
        Context::default().infer(self, allows)
    }
}

pub(super) fn booleans() -> Domain {
    [Point::Bit(true), Point::Bit(false)].into()
}

/// Reuse the receiver's summary when resolving a chain of act methods.
pub(crate) fn install(
    handler: &Instr,
    input: Summary,
    allows: &dyn Fn(&Instr, u64) -> bool,
) -> Result<Summary, Error> {
    Context::default().install(handler, input, allows)
}

impl Value {
    pub fn point(&self) -> Point {
        match self {
            Value::Int(_) => Point::Int(()),
            Value::Bit(x) => Point::Bit(*x),
            Value::Tag(t, x) => Point::Tag(t.clone(), Arc::new(x.point())),
        }
    }

    fn widen(&self) -> Domain {
        match self {
            Value::Int(_) => [Point::Int(())].into(),
            Value::Bit(_) => booleans(),
            Value::Tag(t, x) => tagged(t, x.widen()),
        }
    }
}

fn tagged(t: &Arc<str>, xs: Domain) -> Domain {
    xs.into_iter()
        .map(|x| Point::Tag(t.clone(), Arc::new(x)))
        .collect()
}

fn tag(p: &Point) -> Option<&str> {
    match p {
        Point::Tag(t, _) => Some(t),
        _ => None,
    }
}

impl Summary {
    fn pure(values: Domain) -> Self {
        Self {
            values,
            row: Row::new(),
        }
    }

    pub(super) fn merge(&mut self, other: Self) {
        self.values.extend(other.values);
        self.row.extend(other.row);
    }
}

fn integer(d: &Domain) -> Result<(), Error> {
    if d.iter().all(|p| matches!(p, Point::Int(()))) {
        Ok(())
    } else {
        Err(Error::ExpectedInteger)
    }
}

#[derive(Default)]
struct Context<'a> {
    vars: Vec<Cow<'a, Domain>>,
    slots: Vec<Cow<'a, Summary>>,
}

/// Type a resolved source handler before its receiver is specialized.
/// Bodies in this fragment contain no inner installs.
#[cfg(feature = "syntax")]
pub(crate) fn apply_handler(
    input: Summary,
    ops: &[Arm],
    vals: &[Arm],
    allows: impl Fn(u64) -> bool,
) -> Result<Summary, Error> {
    Context::default().handler(input, ops, vals, allows, &|_, _| false)
}

/// Pure role methods may follow an effectful operand. Check the body
/// with the operand in slot zero and keep the original row intact.
#[cfg(feature = "syntax")]
pub(crate) fn apply_value(mut input: Summary, code: &Instr) -> Result<Summary, Error> {
    let result = local(code, &input.values, &|_, _| false)?;
    if !result.row.is_empty() {
        return Err(Error::BadArm);
    }
    input.values = result.values;
    Ok(input)
}

pub(super) fn local(
    code: &Instr,
    value: &Domain,
    allows: &dyn Fn(&Instr, u64) -> bool,
) -> Result<Summary, Error> {
    Context {
        vars: vec![Cow::Borrowed(value)],
        slots: vec![],
    }
    .infer(code, allows)
}

pub(super) fn body(
    code: &Instr,
    argument: &Domain,
    captured: &Domain,
    k: Option<&Summary>,
    allows: &dyn Fn(&Instr, u64) -> bool,
) -> Result<Summary, Error> {
    let mut env = Context {
        vars: vec![Cow::Borrowed(captured), Cow::Borrowed(argument)],
        slots: k.into_iter().map(Cow::Borrowed).collect(),
    };
    env.infer(code, allows)
}

impl Context<'_> {
    fn read(&self, i: usize) -> Result<&Domain, Error> {
        self.vars
            .iter()
            .rev()
            .nth(i)
            .map(Cow::as_ref)
            .ok_or(Error::Unbound(i))
    }

    fn infer(&mut self, x: &Instr, allows: &dyn Fn(&Instr, u64) -> bool) -> Result<Summary, Error> {
        use Instr::*;
        match x {
            Lit(v) => Ok(Summary::pure(v.widen())),
            Read(i) => Ok(Summary::pure(self.read(*i)?.clone())),
            Seq(a, b) => {
                let arg = self.infer(a, allows)?;
                self.vars.push(Cow::Owned(arg.values));
                let mut out = self.infer(b, allows)?;
                self.vars.pop();
                out.row.extend(arg.row);
                Ok(out)
            }
            Tag(t, a) => {
                let mut s = self.infer(a, allows)?;
                s.values = tagged(t, s.values);
                Ok(s)
            }
            Zero(a) => {
                let mut s = self.infer(a, allows)?;
                integer(&s.values)?;
                s.values = booleans();
                Ok(s)
            }
            Send(key, _) => Ok(Summary {
                values: [Point::Int(())].into(),
                row: [key.clone()].into(),
            }),
            Resume(i, _) | ResumeVar(i, _) => {
                if let ResumeVar(_, j) = x {
                    integer(self.read(*j)?)?;
                }
                let s = self
                    .slots
                    .iter()
                    .rev()
                    .nth(*i)
                    .ok_or(Error::MissingContinuation(*i))?;
                Ok(Summary {
                    values: s.values.clone(),
                    row: s.row.clone(),
                })
            }
            Cases(a, arms) => {
                let s = self.infer(a, allows)?;
                let mut out = self.cases(s.values, arms, allows)?;
                out.row.extend(s.row);
                Ok(out)
            }
            Install(a, ..) => {
                let input = self.infer(a, allows)?;
                self.install(x, input, allows)
            }
        }
    }

    fn install(
        &mut self,
        x: &Instr,
        input: Summary,
        allows: &dyn Fn(&Instr, u64) -> bool,
    ) -> Result<Summary, Error> {
        let Instr::Install(_, ops, vals) = x else {
            return Err(Error::BadArm);
        };
        self.handler(input, ops, vals, |parent| allows(x, parent), allows)
    }

    fn handler(
        &mut self,
        input: Summary,
        ops: &[Arm],
        vals: &[Arm],
        permit: impl Fn(u64) -> bool,
        allows: &dyn Fn(&Instr, u64) -> bool,
    ) -> Result<Summary, Error> {
        let mut out = Summary::default();
        let mut handled = HashSet::new();
        self.slots.push(Cow::Owned(input));
        for arm in ops {
            let key = arm.target.as_ref().ok_or(Error::BadArm)?;
            if !permit(key.parent) {
                return Err(Error::Denied(key.parent));
            }
            let domain = match arm.pattern {
                Pattern::Bind => {
                    if arm.guard.is_none() {
                        handled.insert(key);
                    }
                    booleans()
                }
                Pattern::Bit(b) => [Point::Bit(b)].into(),
                _ => return Err(Error::BadArm),
            };
            out.merge(self.arm(arm, domain, allows)?);
        }
        let mut input = self.slots.pop().expect("handler slot").into_owned();
        input.row.retain(|k| !handled.contains(k));
        out.row.extend(input.row);
        if vals.is_empty() {
            out.values.extend(input.values);
        } else {
            out.merge(self.cases(input.values, vals, allows)?);
        }
        Ok(out)
    }

    fn arm(
        &mut self,
        a: &Arm,
        d: Domain,
        allows: &dyn Fn(&Instr, u64) -> bool,
    ) -> Result<Summary, Error> {
        self.vars.push(Cow::Owned(d));
        let mut out = Summary::default();
        if let Some(g) = &a.guard {
            let t = self.infer(g, allows)?;
            if !t.values.iter().all(|p| matches!(p, Point::Bit(_))) {
                return Err(Error::ExpectedBoolean);
            }
            out.row = t.row;
        }
        out.merge(self.infer(&a.body, allows)?);
        self.vars.pop();
        Ok(out)
    }

    fn cases(
        &mut self,
        values: Domain,
        arms: &[Arm],
        allows: &dyn Fn(&Instr, u64) -> bool,
    ) -> Result<Summary, Error> {
        let mut out = Summary::default();
        let mut pending: Vec<_> = values.iter().collect();
        for a in arms {
            if a.target.is_some() {
                return Err(Error::BadArm);
            }
            // A surviving tag exposes its entire original payload.
            let visible: HashSet<_> = pending.iter().map(|p| tag(p)).collect();
            let bound = values
                .iter()
                .filter(|p| visible.contains(&tag(p)))
                .filter_map(|p| a.pattern.pick(p).cloned())
                .collect();
            out.merge(self.arm(a, bound, allows)?);
            if a.guard.is_none() {
                pending.retain(|p| a.pattern.pick(p).is_none());
            }
        }
        if let Some(p) = pending.iter().min() {
            return Err(Error::Uncovered((*p).clone()));
        }
        Ok(out)
    }
}
