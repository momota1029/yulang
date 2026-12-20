//! Prepare a checked scalar image once. Relocate forward jumps after
//! fusing pure reads. A target can enter the first read, never its tail.
use super::{CallPlan, Cmd, Source, Word, WordPlan};
use crate::recursive::branch::{Instruction as I, Op, Program, Step};

mod jump;

impl WordPlan {
    pub(crate) fn prepare(program: &Program, steps: &[Step]) -> Option<Self> {
        if program.relocation.is_some() {
            // Shared string appends never contain integer operations.
            return None;
        }
        if steps.iter().any(|op| {
            !matches!(
                op,
                Step::Eval(_)
                    | Step::EvalRange { .. }
                    | Step::Set { .. }
                    | Step::Unless { .. }
                    | Step::Jump(_)
            )
        }) {
            return None;
        }
        let image = program.image();
        // A second representation only pays for itself in arithmetic code.
        if !image.bodies.iter().any(|b| arithmetic(&b.code)) {
            return None;
        }
        let mut sites = Vec::new();
        let bodies = image
            .bodies
            .iter()
            .map(|body| tape(&body.code, &mut sites))
            .collect::<Option<_>>()?;
        Some(Self { bodies })
    }
}

fn arithmetic(code: &[I]) -> bool {
    code.iter().any(|op| {
        matches!(
            op,
            I::Op(Op::Add | Op::Sub | Op::Mul | Op::Less | Op::Greater | Op::Eq)
        )
    })
}

impl CallPlan {
    pub(crate) fn prepare(program: &Program) -> Option<Self> {
        if program.relocation.is_some() {
            return None;
        }
        let image = program.image();
        // Body zero is the dummy module entry. Ignore the potentially large
        // private initializer suffix, including every mutable document input.
        let public = &image.bodies[..image.public()];
        if public.len() <= 1 || !public.iter().any(|b| arithmetic(&b.code)) {
            return None;
        }
        let mut sites = Vec::new();
        let mut bodies = public
            .iter()
            .map(|body| {
                if body.code.iter().any(|i| matches!(i, I::Capture(_))) {
                    return Vec::new();
                }
                tape(&body.code, &mut sites).unwrap_or_default()
            })
            .collect::<Vec<_>>();
        // Image::ordered guarantees public call targets. If any tape is
        // missing, exclude its SCC and every transitive caller before entry.
        if bodies.iter().any(Vec::is_empty) {
            let edges = public
                .iter()
                .map(|body| {
                    body.entries
                        .stored()
                        .iter()
                        .flatten()
                        .flat_map(|entry| entry.calls.iter().map(|address| address / super::STRIDE))
                        .collect::<Vec<_>>()
                })
                .collect::<Vec<_>>();
            let blocked = (0..public.len()).filter(|&i| bodies[i].is_empty());
            let groups = crate::recursive::graph::partition(&edges, blocked);
            for (i, body) in bodies.iter_mut().enumerate() {
                if !groups.safe[groups.index[i]] {
                    *body = Vec::new();
                }
            }
        }
        bodies
            .iter()
            .skip(1)
            .any(|t| !t.is_empty())
            .then_some(Self(WordPlan { bodies }))
    }
}

#[derive(Default)]
struct Site {
    target: bool,
    tail: bool,
    offset: usize,
}

fn source(i: &I) -> Option<Source> {
    Some(match i {
        I::Capture(i) => Source::Cell(*i),
        I::Load(i) => Source::Local(*i),
        I::Push(v) => Source::Literal(Word::pack(v.clone())),
        _ => return None,
    })
}

fn tape(code: &[I], sites: &mut Vec<Site>) -> Option<Vec<Cmd>> {
    // Unsupported control flow falls back before any execution.
    jump::index(code, sites)?;
    let mut out = Vec::new();
    let mut pc = 0;
    while pc < code.len() {
        sites[pc].offset = out.len();
        let cmd = match &code[pc] {
            i @ (I::Capture(_) | I::Load(_) | I::Push(_)) => {
                let x = source(i)?;
                if let Some(I::Op(op)) = code.get(pc + 2)
                    && !sites[pc + 1].target
                    && !sites[pc + 2].target
                    && let Some(y) = source(&code[pc + 1])
                {
                    pc += 2;
                    Cmd::Pair(x, y, *op)
                } else {
                    Cmd::Get(x)
                }
            }
            I::Op(op) => Cmd::Op(*op),
            I::Invoke(slot) => Cmd::Invoke {
                slot: *slot,
                tail: sites.get(pc + 1)?.tail,
            },
            I::Jump(to) => Cmd::Jump(*to),
            I::JumpUnless(to) => Cmd::Unless(*to),
            I::Cast(base) => Cmd::Cast(*base),
            I::Display => Cmd::Display,
            I::Stop => Cmd::Stop,
            I::Return => Cmd::Return,
            _ => return None,
        };
        out.push(cmd);
        pc += 1;
    }
    for op in &mut out {
        if let Cmd::Jump(to) | Cmd::Unless(to) = op {
            *to = sites[*to].offset;
        }
    }
    Some(out)
}

#[cfg(test)]
mod jump_tests;

#[cfg(test)]
#[test]
fn exclude_callers_of_a_captured_read_but_keep_independent_calls() {
    use crate::recursive::branch::{Binding, Expr, Function, STRIDE, Value};
    let int = |n: i64| Expr::Literal(Value::Num(n.into()));
    let call = |i| Expr::Call(i, Box::new(int(7)));
    let fun = |body| Function {
        bindings: vec![],
        body,
    };
    let program = Program::module(
        vec![
            Function {
                bindings: vec![int(10), call(1), call(3)],
                body: int(0),
            },
            fun(call(2)),
            fun(Expr::Capture(0)),
            fun(Expr::Binary(
                Op::Add,
                Box::new(Expr::Read(0)),
                Box::new(int(1)),
            )),
        ],
        &[Binding::Value(0), Binding::Value(1), Binding::Value(2)],
    )
    .unwrap();
    let plan = CallPlan::prepare(&program).unwrap();
    let vm = plan.machine(program.image());
    assert!(!vm.accepts(STRIDE));
    assert!(!vm.accepts(2 * STRIDE));
    assert!(vm.accepts(3 * STRIDE));
    let mut values = vec![];
    let result = program.run_script(
        &[Step::Eval(0), Step::Eval(1), Step::Eval(2)],
        4,
        Some(&plan),
        None,
        |_, _| None,
        |_, v| {
            values.push(v.clone());
            Some(())
        },
    );
    assert!(result.is_some());
    assert_eq!(values, [10, 10, 8].map(|n| Value::Num(n.into())));
}
