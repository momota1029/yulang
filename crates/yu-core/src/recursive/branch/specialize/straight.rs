//! Fixed scalar initializers. Reads are strictly backward, and no
//! operation constrains an unknown input. Keep the ordinary image verifier
//! as the final check. Never publish a partial cache on fallback.
use super::super::{Expr, Function, Links, Op, Program, Signature, Value, infer::Profile};
use super::{Base, Body, Cache, I, Image, KINDS, Mask, Union};
use std::sync::Arc;

pub(in super::super) fn compile(
    functions: &[Function],
    links: &Links,
    old: &Cache,
    next: &mut Cache,
) -> Option<Program> {
    let [entry] = functions else { return None };
    if !links.flow.is_empty() || !links.equal.is_empty() {
        return None;
    }
    let Expr::Literal(value) = &entry.body else {
        return None;
    };
    let mut bodies = Vec::with_capacity(entry.bindings.len() + 1);
    let mut reused = 0;
    for expr in std::iter::once(&entry.body).chain(&entry.bindings) {
        let i = bodies.len();
        let (op, result) = OpCode::read(expr, &bodies)?;
        let body = if let Some(prev) = old.straight.get(i)
            && prev.entries[Base::Bool as usize].as_ref()?.returns == result
            && op.matches(&prev.code)
        {
            reused += 1;
            prev.clone()
        } else {
            Arc::new(Body {
                code: op.emit(),
                entries: KINDS.map(|a| {
                    (i == 0 || a == Base::Bool).then(|| Mask::Scalar(result).entry(Vec::new()))
                }),
            })
        };
        bodies.push(body);
    }
    let executable = Image {
        bodies,
        layouts: Default::default(),
        initializers: entry.bindings.len(),
    }
    .link()
    .ok()?;
    next.reused = reused;
    next.generated = executable.0.bodies.len() - reused;
    next.straight = executable.0.bodies.clone();
    Some(Program {
        executable,
        signatures: vec![Profile::Scalar(Signature {
            upper: Union::ALL,
            lower: Union::atom(value.kind()),
            forwards: false,
        })],
    })
}

enum OpCode<'a> {
    Load(Source<'a>),
    Display(Source<'a>),
    Append(Source<'a>, Source<'a>),
}

impl<'a> OpCode<'a> {
    fn read(expr: &'a Expr, bodies: &[Arc<Body>]) -> Option<(Self, Union)> {
        let string = Union::atom(Base::Str);
        match expr {
            Expr::Binary(Op::Append, l, r) => {
                let (a, x) = Source::read(l, bodies)?;
                let (b, y) = Source::read(r, bodies)?;
                (x == string && y == string).then_some((Self::Append(a, b), string))
            }
            Expr::Display(e) => Some((Self::Display(Source::read(e, bodies)?.0), string)),
            _ => {
                let (a, x) = Source::read(expr, bodies)?;
                Some((Self::Load(a), x))
            }
        }
    }

    fn matches(&self, code: &[I]) -> bool {
        match (self, code) {
            (Self::Load(a), [x, I::Return]) | (Self::Display(a), [x, I::Display, I::Return]) => {
                a.matches(x)
            }
            (Self::Append(a, b), [x, y, I::Op(Op::Append), I::Return]) => {
                a.matches(x) && b.matches(y)
            }
            _ => false,
        }
    }

    fn emit(self) -> Vec<I> {
        match self {
            Self::Load(a) => vec![a.emit(), I::Return],
            Self::Display(a) => vec![a.emit(), I::Display, I::Return],
            Self::Append(a, b) => vec![a.emit(), b.emit(), I::Op(Op::Append), I::Return],
        }
    }
}

enum Source<'a> {
    Literal(&'a Value),
    Cell(usize),
}

impl<'a> Source<'a> {
    fn read(e: &'a Expr, bodies: &[Arc<Body>]) -> Option<(Self, Union)> {
        match e {
            Expr::Literal(v) => Some((Self::Literal(v), Union::atom(v.kind()))),
            // Body zero is the entry, so a positive frame number is
            // already the index of the corresponding initializer body.
            Expr::Read(i) => Some((
                Self::Cell(i.checked_sub(1)?),
                bodies.get(*i)?.entries[Base::Bool as usize]
                    .as_ref()?
                    .returns,
            )),
            _ => None,
        }
    }

    fn matches(&self, op: &I) -> bool {
        match (self, op) {
            (Self::Literal(v), I::Push(x)) => *v == x,
            (Self::Cell(i), I::Capture(j)) => i == j,
            _ => false,
        }
    }

    fn emit(self) -> I {
        match self {
            Self::Literal(v) => I::Push(v.clone()),
            Self::Cell(i) => I::Capture(i),
        }
    }
}
