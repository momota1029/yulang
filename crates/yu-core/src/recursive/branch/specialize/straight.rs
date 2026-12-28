//! Fixed scalar initializers. Reads are strictly backward, and no
//! operation constrains an unknown input. Fresh images pass the full verifier.
//! Edits check individual initializers and the bounds of previously verified
//! ranges. Never publish a partial cache on fallback.
use super::super::relocation::{Map, Pages, Span};
use super::super::{Expr, Function, Links, Op, Program, Signature, Value, infer::Profile};
use super::Check;
use super::{Base, Body, Cache, Entries, I, Image, KINDS, Mask, Union};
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
    let mut bodies: Vec<Arc<Body>> = Vec::with_capacity(entry.bindings.len() + 1);
    let mut reused = 0;
    for expr in std::iter::once(&entry.body).chain(&entry.bindings) {
        let (body, _) = initializer(
            expr,
            bodies.len(),
            |i| result_of(bodies.get(i)?),
            old,
            &mut reused,
        )?;
        bodies.push(body);
    }
    let executable = Image {
        bodies: bodies.into(),
        layouts: Default::default(),
        initializers: entry.bindings.len(),
    }
    .link()
    .ok()?;
    next.reused = reused;
    next.generated = executable.0.bodies.len() - reused;
    let mut pages = Pages::default();
    let super::BodyTable::Shared(bodies) = &executable.0.bodies else {
        unreachable!("only shared bodies are installed in the cache")
    };
    for body in bodies {
        pages.push(body.clone());
    }
    next.straight = Arc::new(pages);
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

fn result_of(body: &Body) -> Option<Union> {
    Some(body.entries[Base::Bool as usize].as_ref()?.returns)
}

fn initializer(
    expr: &Expr,
    i: usize,
    lookup: impl Fn(usize) -> Option<Union> + Copy,
    old: &Cache,
    reused: &mut usize,
) -> Option<(Arc<Body>, Union)> {
    let (op, result) = OpCode::read(expr, lookup)?;
    let body = if let Some((prev, 0)) = old.straight.get(i)
        && prev.entries[Base::Bool as usize].as_ref()?.returns == result
        && op.matches(&prev.code)
    {
        *reused += 1;
        prev.clone()
    } else {
        Arc::new(Body {
            code: op.emit(),
            entries: if i == 0 {
                KINDS
                    .map(|_| Some(Mask::Scalar(result).entry(Vec::new())))
                    .into()
            } else {
                Entries::Boolean(Some(Mask::Scalar(result).entry(Vec::new())))
            },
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
    fn read(
        expr: &'a Expr,
        lookup: impl Fn(usize) -> Option<Union> + Copy,
    ) -> Option<(Self, Union)> {
        let string = Union::atom(Base::Str);
        match expr {
            Expr::Binary(Op::Append, l, r) => {
                let (a, x) = Source::read(l, lookup)?;
                let (b, y) = Source::read(r, lookup)?;
                (x == string && y == string).then_some((Self::Append(a, b), string))
            }
            Expr::Display(e) => Some((Self::Display(Source::read(e, lookup)?.0), string)),
            _ => {
                let (a, x) = Source::read(expr, lookup)?;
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
    fn read(e: &'a Expr, lookup: impl Fn(usize) -> Option<Union> + Copy) -> Option<(Self, Union)> {
        match e {
            Expr::Literal(v) => Some((Self::Literal(v), Union::atom(v.kind()))),
            // Body zero is the entry, so a positive frame number is
            // already the index of the corresponding initializer body.
            Expr::Read(i) => Some((Self::Cell(i.checked_sub(1)?), lookup(*i)?)),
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
// Old ranges are sealed by Row::read and need only a locality check.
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
    let mut check = Check::default();
    let mut pages = Pages::default();
    let layouts = Default::default();
    let mut reused = 0;
    let mut shared = 0;
    let mut shifted = 0;
    loop {
        let i = pages.len();
        if let Some(span) = spans.next_if(|s| i == s.start + 1) {
            shifted += pages.splice(&old.straight, span.previous + 1, span.len)?;
            shared += span.len;
            continue;
        }
        let Some(expr) = fresh.next() else { break };
        let lookup = |index| result_of(pages.get(index)?.0);
        let (body, result) = initializer(expr, i, lookup, old, &mut reused)?;
        let actual = check.scan_with::<true>(
            &layouts,
            &body.code,
            Base::Bool,
            |_, _| None,
            |_, slot| lookup(slot.checked_add(1)?).map(Mask::Scalar),
        )?;
        if actual.scalar()? != result {
            return None;
        }
        pages.push(body);
    }
    if spans.next().is_some() || shared == 0 {
        return None;
    }
    let entry = pages.get(0)?.0.clone();
    next.reused = shared + reused;
    next.generated = pages.len() - next.reused;
    next.shared_cells = shared;
    next.shifted_cells = shifted;
    next.straight = Arc::new(pages);
    Some(Program {
        executable: super::Executable(Image {
            initializers: 0,
            bodies: vec![entry].into(),
            layouts,
        }),
        relocation: Some(Map::new(next.straight.clone())),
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
    assert!(Arc::ptr_eq(
        old.straight.get(2).unwrap().0,
        next.straight.get(3).unwrap().0
    ));
    assert_eq!(next.shifted_cells, 2);
    let mut last = Cache::default();
    let again = Span {
        start: 3,
        previous: 1,
        len: 2,
    };
    let moved_again = shared(&[text(), text(), text()], &[again], &next, &mut last).unwrap();
    assert!(Arc::ptr_eq(
        old.straight.get(2).unwrap().0,
        last.straight.get(5).unwrap().0
    ));
    assert!(matches!(
        moved_again.image().bodies[5].code[0],
        I::Capture(3)
    ));
    assert!(matches!(moved.image().bodies[3].code[0], I::Capture(1)));
}
