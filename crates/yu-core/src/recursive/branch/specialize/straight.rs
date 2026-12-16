//! Fixed scalar initializers. Reads are strictly backward, and no
//! operation constrains an unknown input. Fresh images pass the full verifier.
//! Edits check individual initializers and the bounds of previously verified
//! ranges. Never publish a partial cache on fallback.
use super::super::relocation::{Address, Map, Span};
use super::super::{Expr, Function, Links, Op, Program, Signature, Value, infer::Profile};
use super::Check;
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
        let (body, _) = initializer(expr, &bodies, old, &mut reused)?;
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
    next.addresses = next
        .straight
        .iter()
        .enumerate()
        .map(|(i, b)| Address::read(i.saturating_sub(1), b))
        .collect();
    Some(Program {
        executable,
        relocation: None,
        signatures: vec![Profile::Scalar(Signature {
            upper: Union::ALL,
            lower: Union::atom(value.kind()),
            forwards: false,
        })],
    })
}

fn initializer(
    expr: &Expr,
    bodies: &[Arc<Body>],
    old: &Cache,
    reused: &mut usize,
) -> Option<(Arc<Body>, Union)> {
    let i = bodies.len();
    let (op, result) = OpCode::read(expr, bodies)?;
    let body = if let Some(prev) = old.straight.get(i)
        && !old.addresses.get(i)?.shifted()
        && prev.entries[Base::Bool as usize].as_ref()?.returns == result
        && op.matches(&prev.code)
    {
        *reused += 1;
        prev.clone()
    } else {
        Arc::new(Body {
            code: op.emit(),
            entries: KINDS.map(|a| {
                (i == 0 || a == Base::Bool).then(|| Mask::Scalar(result).entry(Vec::new()))
            }),
        })
    };
    Some((body, result))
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

// Validate newly written initializers against this version's prefix.
// Old ranges are sealed by Address::read and need only a locality check.
pub(in super::super) fn shared(
    fresh: &[Expr],
    spans: &[Span],
    old: &Cache,
    next: &mut Cache,
) -> Option<Program> {
    if !old.is_straight() {
        return None;
    }
    let mut spans = spans.iter().peekable();
    let mut fresh = std::iter::once(&Expr::Literal(Value::Bit(false))).chain(fresh);
    let mut check = Check {
        globals: Vec::with_capacity(old.straight.len()),
        ..Default::default()
    };
    let mut bodies = Vec::with_capacity(old.straight.len());
    let mut addresses = Vec::with_capacity(old.addresses.len());
    let layouts = Default::default();
    let mut reused = 0;
    let mut shared = 0;
    let mut shifted = 0;
    let text = Mask::Scalar(Union::atom(Base::Str));
    loop {
        let i = bodies.len();
        if let Some(span) = spans.next_if(|s| i == s.start + 1) {
            let from = span.previous + 1;
            let range = from..from + span.len;
            let delta = isize::try_from(i)
                .ok()?
                .checked_sub(isize::try_from(from).ok()?)?;
            for (j, addr) in old.addresses.get(range.clone())?.iter().enumerate() {
                let placed = addr.moved(j, delta)?;
                shifted += usize::from(placed.shifted());
                addresses.push(placed);
            }
            bodies.extend_from_slice(old.straight.get(range)?);
            check
                .globals
                .resize(check.globals.len() + span.len, text.clone());
            shared += span.len;
            continue;
        }
        let Some(expr) = fresh.next() else { break };
        let (body, result) = initializer(expr, &bodies, old, &mut reused)?;
        let actual = check.scan::<true>(&layouts, &body.code, Base::Bool, |_, _| None)?;
        if actual.scalar()? != result {
            return None;
        }
        if i > 0 {
            check.globals.push(Mask::Scalar(result));
        }
        addresses.push(Address::read(i.saturating_sub(1), &body));
        bodies.push(body);
    }
    if spans.next().is_some() || shared == 0 {
        return None;
    }
    next.addresses = addresses.into();
    next.reused = shared + reused;
    next.generated = bodies.len() - next.reused;
    next.shared_cells = shared;
    next.shifted_cells = shifted;
    next.straight = bodies.clone();
    Some(Program {
        executable: super::Executable(Image {
            initializers: bodies.len() - 1,
            bodies,
            layouts,
        }),
        relocation: Some(Map::new(next.addresses.clone())),
        signatures: vec![Profile::Scalar(Signature {
            upper: Union::ALL,
            lower: Union::atom(Base::Bool),
            forwards: false,
        })],
    })
}
#[cfg(test)]
#[test]
fn sharing_requires_every_load_to_stay_inside_the_range() {
    let text = || Expr::Literal(Value::Text("x".into()));
    let append = |left| Expr::Binary(Op::Append, Box::new(left), Box::new(text()));
    let mut old = Cache::default();
    let f = Function {
        bindings: vec![append(text()), append(Expr::Read(1)), text()],
        body: Expr::Literal(Value::Bit(false)),
    };
    compile(&[f], &Links::default(), &Cache::default(), &mut old).unwrap();
    let mut next = Cache::default();
    // The preceding slot exists and is a string, but isn't in the saved range.
    let cut = Span {
        start: 1,
        previous: 1,
        len: 1,
    };
    assert!(shared(&[text()], &[cut], &old, &mut next).is_none());
    let other = Span {
        start: 0,
        previous: 2,
        len: 1,
    };
    assert!(shared(&[], &[other], &old, &mut next).is_none());
    assert!(!next.is_straight());
    let both = Span {
        start: 1,
        previous: 0,
        len: 2,
    };
    let moved = shared(&[text()], &[both], &old, &mut next).unwrap();
    assert!(Arc::ptr_eq(&old.straight[2], &next.straight[3]));
    assert_eq!(next.shifted_cells, 2);
    let mut last = Cache::default();
    let again = Span {
        start: 3,
        previous: 1,
        len: 2,
    };
    let moved_again = shared(&[text(), text(), text()], &[again], &next, &mut last).unwrap();
    assert!(Arc::ptr_eq(&old.straight[2], &last.straight[5]));
    assert!(matches!(
        moved_again.image().bodies[5].code[0],
        I::Capture(3)
    ));
    assert!(matches!(moved.image().bodies[3].code[0], I::Capture(1)));
}
