//! Keep snapshots of the resolved expressions and script steps before
//! compilation and validation. The independently captured machine rows
//! are read only after preparation. No source operand is taken from them.
use super::*;
use crate::recursive::branch::{Binding, Bindings, Expr, Function, Links};

fn term(e: &Expr) -> String {
    match e {
        Expr::Literal(v) => format!("(.literal {})", value(v)),
        Expr::Read(i) => format!("(.read {i})"),
        Expr::Capture(i) => format!("(.capture {i})"),
        Expr::Binary(f, a, b) => format!("(.binary {} {} {})", op(*f), term(a), term(b)),
        Expr::Branch(g, a, b) => format!("(.branch {} {} {})", term(g), term(a), term(b)),
        Expr::Select(rows, fallback) => rows.iter().rev().fold(term(fallback), |rest, (g, a)| {
            format!("(.branch {} {} {rest})", term(g), term(a))
        }),
        Expr::Call(i, a) => format!("(.call {i} {})", term(a)),
        Expr::Display(a) => format!("(.unary .display {})", term(a)),
        Expr::Abort(a) => format!("(.unary .stop {})", term(a)),
        Expr::Ascribe(types, a) => format!("(.ascribe {} {})", mask(*types), term(a)),
        _ => panic!("unsupported resolved scalar expression"),
    }
}

impl Program {
    pub(in crate::recursive::branch) fn trace_input(
        functions: &[Function],
        slots: Option<Bindings<'_>>,
        links: &Links,
    ) {
        TRACE.with_borrow_mut(|slot| {
            let Some(t) = slot else { return };
            let identity;
            let slots = match slots.unwrap() {
                Bindings::Table(slots) => slots,
                Bindings::Identity(len) => {
                    identity = (0..len).map(Binding::Value).collect::<Vec<_>>();
                    &identity
                }
            };
            assert!(t.input.is_empty() && !slots.is_empty());
            let (entry, defs) = functions.split_first().unwrap();
            let slots = list(slots, |s| match s {
                Binding::Value(i) => format!("some {i}"),
                _ => "none".into(),
            });
            let fs = defs
                .iter()
                .map(|f| {
                    let locals = f.bindings.iter().map(term).collect::<Vec<_>>();
                    format!("([{}],{})", locals.join(","), term(&f.body))
                })
                .collect::<Vec<_>>();
            let vs = entry.bindings.iter().map(term).collect::<Vec<_>>();
            let edges = |vs: &[(usize, usize)]| {
                vs.iter()
                    .map(|(a, b)| format!("({a},{b})"))
                    .collect::<Vec<_>>()
                    .join(",")
            };
            t.input = format!(
                "{slots},{},[{}],[{}],[{}],[{}]",
                term(&entry.body),
                fs.join(","),
                vs.join(","),
                edges(&links.equal),
                edges(&links.flow)
            );
        });
    }

    pub(in crate::recursive::branch) fn trace_steps(steps: &[Step]) {
        TRACE.with_borrow_mut(|slot| {
            let Some(t) = slot else { return };
            assert!(t.source_steps.is_empty());
            t.source_steps = steps_text(steps);
        });
    }
}

pub(super) fn evidence(proof: &mut String, i: usize, t: &Trace) {
    assert!(!t.input.is_empty() && !t.source_steps.is_empty());
    writeln!(
        proof,
        "def input{i} : Expr.Input := ⟨{},{}⟩",
        t.input, t.source_steps
    )
    .unwrap();
    writeln!(
        proof,
        "theorem emitted{i} : Expr.verify input{i} program{i} = true := by decide +kernel"
    )
    .unwrap();
    writeln!(proof, "def module{i} := Expr.moduleOf emitted{i}").unwrap();
    writeln!(
        proof,
        "example := Expr.selection.mp (Expr.verified emitted{i}).1"
    )
    .unwrap();
    writeln!(proof, "theorem linked{i} : Expr.check module{i}.defs rows{i} = true := (Expr.verified emitted{i}).2.1").unwrap();
    writeln!(proof, "theorem typed{i} : Script.check (module{i}.program rows{i}) = true := Expr.certified emitted{i} safe{i}").unwrap();
    writeln!(
        proof,
        "example := Expr.public_inputs linked{i} valid{i} inferred{i} (by decide +kernel)"
    )
    .unwrap();
    writeln!(
        proof,
        "example := Expr.script (m := module{i}) linked{i} typed{i}"
    )
    .unwrap();
    writeln!(
        proof,
        "example (b n : Nat) (s : Script.State) := @Expr.safe_prefix module{i} rows{i} b n s linked{i} typed{i}"
    )
    .unwrap();

    if i == 1 {
        // Each altered row still has ordinary scalar operands and forward labels.
        for (from, to) in [
            (".test 6", ".test 4"),
            (".jump 10", ".jump 7"),
            (".invoke 0", ".invoke 1"),
            ("#[6]", "#[0]"),
        ] {
            let altered = changed(&t.file, from, to);
            writeln!(
                proof,
                "example : Expr.verify input{i} ⟨{altered},{},{}⟩ = false := by decide +kernel",
                t.slots, t.code
            )
            .unwrap();
        }
        for (from, to) in [("(.num (4))", "(.num (5))"), ("(.call 1", "(.call 0")] {
            let altered = changed(&t.input, from, to);
            writeln!(
                proof,
                "example : Expr.verify ⟨{altered},{}⟩ program{i} = false := by decide +kernel",
                t.source_steps
            )
            .unwrap();
        }
    }
    if i >= 11 {
        let (from, to) = match i {
            11 | 14 => ("(.rational .add)", ".add"),
            12 => ("(.real .add)", "(.rational .add)"),
            13 => ("(.real .less)", ".less"),
            _ => unreachable!(),
        };
        let changed_op = changed(&t.file, from, to);
        writeln!(
            proof,
            "example : Expr.verify input{i} ⟨{changed_op},{},{}⟩ = false := by decide +kernel",
            t.slots, t.code
        )
        .unwrap();
    }
    if i == 10 {
        // Slot 2 is a temporary during evaluation of the second binding.
        // Reading it before the binding is committed must be rejected.
        for (old, new) in [("(.read 0)", "(.read 2)"), ("(.read 2)", "(.read 1)")] {
            let bad = changed(&t.input, old, new);
            writeln!(
                proof,
                "example : Expr.verify ⟨{bad},{}⟩ program{i} = false := by decide +kernel",
                t.source_steps
            )
            .unwrap();
        }
    }
    if i == 9 {
        let altered = changed(&t.input, ".read 2", ".read 1");
        let steps = changed(&t.source_steps, ".test 2 5", ".test 2 6");
        for (terms, code) in [(&altered, &t.source_steps), (&t.input, &steps)] {
            writeln!(
                proof,
                "example : Expr.verify ⟨{terms},{code}⟩ program{i} = false := by decide +kernel"
            )
            .unwrap();
        }
    }
}

// Deliberately use the resolved IR. Script lowering often turns the same
// bindings into detached module cells before invoking the scalar compiler.
pub(super) fn locals() -> Trace {
    let number = |i: i32| Expr::Literal(Value::Num(i.into()));
    let binary = |op, a, b| Expr::Binary(op, Box::new(a), Box::new(b));
    let call = |a| Expr::Call(1, Box::new(a));
    let read = Expr::Read;
    let entry = Function {
        bindings: vec![call(number(4))],
        body: Expr::Literal(Value::Bit(false)),
    };
    let recursive = Function {
        bindings: vec![
            binary(Op::Sub, read(0), number(1)),
            binary(Op::Mul, read(0), read(0)),
        ],
        body: Expr::Branch(
            Box::new(binary(Op::Less, read(1), number(1))),
            Box::new(read(2)),
            Box::new(binary(Op::Add, call(read(1)), read(2))),
        ),
    };
    execute(entry, recursive, "30")
}

// The operand of Add is obtained only through an imported forwarding
// dependency. Its rank is absent from the callee's lower output mask.
pub(super) fn forwarded() -> Trace {
    let number = |i: i32| Expr::Literal(Value::Num(i.into()));
    let binary = |op, a, b| Expr::Binary(op, Box::new(a), Box::new(b));
    let call = |a| Expr::Call(1, Box::new(a));
    let entry = Function {
        bindings: vec![binary(
            Op::Add,
            call(binary(Op::Div, number(1), number(2))),
            number(2),
        )],
        body: Expr::Literal(Value::Bit(false)),
    };
    let recursive = Function {
        bindings: vec![],
        body: Expr::Branch(
            Box::new(binary(Op::Eq, number(7), number(7))),
            Box::new(Expr::Read(0)),
            Box::new(call(Expr::Read(0))),
        ),
    };
    execute(entry, recursive, "5/2")
}

fn execute(entry: Function, recursive: Function, expected: &str) -> Trace {
    TRACE.with_borrow_mut(|slot| *slot = Some(Trace::default()));
    let p = Program::closed(
        vec![entry, recursive],
        &[Binding::Value(0)],
        Default::default(),
        None,
    )
    .unwrap();
    let mut steps = [Step::Eval(0)];
    assert!(p.check_steps(&mut steps, |_| {
        crate::recursive::branch::handlers::Kind::Scalar
    }));
    let plan = WordPlan::prepare(&p, &steps).unwrap();
    let out = plan.run(
        &p,
        &steps,
        5,
        |_| true,
        |i, v| {
            assert_eq!((i, v.to_string().as_str()), (0, expected));
            Some(())
        },
    );
    assert!(matches!(out, Some(Exit::Return(Outcome::Value(_)))));
    TRACE.take().unwrap()
}
