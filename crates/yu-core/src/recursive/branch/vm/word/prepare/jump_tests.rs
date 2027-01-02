use super::*;
use crate::fatal::Exit;
use crate::recursive::branch::{Expr, Function, Outcome, Value, vm::word::Machine};

#[test]
fn check_jump_pair_reads_first_operand_from_original_stack_slot() {
    let num = |n: i32| Value::Num(n.into());
    let constant = || {
        Program::compile(vec![Function {
            bindings: vec![],
            body: Expr::Literal(num(0)),
        }])
        .unwrap()
    };
    // Both [Pair, Return] and the normal command loop must agree
    // with the general VM on an image accepted by Image::link.
    for suffix in [false, true] {
        let mut image = constant().into_image();
        let mut code = vec![I::Push(num(7)), I::Load(1), I::Op(Op::Add)];
        let expected = if suffix {
            code.extend([I::Push(num(1)), I::Op(Op::Add)]);
            15
        } else {
            14
        };
        code.push(I::Return);
        let crate::recursive::branch::image::BodyTable::Owned(bodies) = &mut image.bodies else {
            panic!("ordinary compilation owns its bodies")
        };
        bodies[0].code = code;
        let exe = image.link().unwrap();
        assert_eq!(
            exe.run(0, Value::Bit(false), 1),
            Some(Exit::Return(Outcome::Value(num(expected))))
        );
        let mut program = constant();
        program.executable = exe;
        let plan = WordPlan::prepare(&program, &[]).unwrap();
        assert!(matches!(plan.bodies[0].first(), Some(Cmd::Pair(..))));
        let mut machine = Machine {
            plan: &plan,
            image: program.image(),
            cells: Vec::new(),
            stack: Vec::new(),
            frames: Vec::new(),
        };
        assert!(matches!(machine.eval(0,1), Ok(Word::Small(n)) if n == i64::from(expected)));
    }
}

fn wire(code: &[I]) -> String {
    let op = |i: &I| match i {
        I::Load(_) | I::Capture(_) | I::Push(_) => ".get".into(),
        I::Invoke(_) => ".invoke".into(),
        I::Op(_) => ".binary".into(),
        I::Jump(to) => format!(".jump {to}"),
        I::JumpUnless(to) => format!(".test {to}"),
        I::Return => ".ret".into(),
        _ => ".other".into(),
    };
    format!("#[{}]", code.iter().map(op).collect::<Vec<_>>().join(","))
}

// Read offsets at group heads only. Advancing by the *actual command*
// avoids assuming which reads could be fused in the input code.
fn observe(code: &[I], sites: &mut Vec<Site>) -> String {
    use crate::recursive::branch::vm::returns;
    let out = tape(code, sites).unwrap();
    let probes = sites
        .iter()
        .enumerate()
        .map(|(i, s)| {
            let chased = returns(code, i);
            assert_eq!(chased, s.tail);
            format!("({chased},{},{})", s.tail, s.target)
        })
        .collect::<Vec<_>>();
    let mut pc = 0;
    let mut cmds = Vec::new();
    for (offset, cmd) in out.iter().enumerate() {
        assert_eq!(sites[pc].offset, offset);
        let mut bit = String::from("none");
        let op = match cmd {
            Cmd::Get(_) => ".get".into(),
            Cmd::Op(_) => ".binary".into(),
            Cmd::Invoke { tail, .. } => {
                bit = format!("some {tail}");
                ".invoke".into()
            }
            Cmd::Jump(to) => format!(".jump {to}"),
            Cmd::Unless(to) => format!(".test {to}"),
            Cmd::Return => ".ret".into(),
            Cmd::Pair(..) | Cmd::Display | Cmd::Stop | Cmd::Cast(_) => ".other".into(),
        };
        let fused = matches!(cmd, Cmd::Pair(..));
        cmds.push(format!("({pc},{op},{bit},{fused})"));
        pc += if fused { 3 } else { 1 };
    }
    assert_eq!(pc, code.len());
    format!("(some ([{}],[{}]))", probes.join(","), cmds.join(","))
}

#[test]
fn check_jump_index() {
    use std::fmt::Write;
    let mut file = String::from("import Yulang.JumpRust\nopen Yulang.Jump.Rust\n");
    let mut sites = Vec::new();
    let mut emit = |code: &[I], changes: &[(&str, &str)]| {
        let actual = observe(code, &mut sites);
        let input = wire(code);
        writeln!(
            file,
            "example : check {input} {actual} = true := by decide +kernel"
        )
        .unwrap();
        for &(old, new) in changes {
            let changed = actual.replacen(old, new, 1);
            assert_ne!(changed, actual);
            writeln!(
                file,
                "example : check {input} {changed} = false := by decide +kernel"
            )
            .unwrap();
        }
    };
    // A real nested branch has two jumps between the call and Return.
    // The other arm tests both a regular call and an interior fusion.
    let lit = || Expr::Literal(Value::Num(7.into()));
    let add = |a, b| Expr::Binary(Op::Add, Box::new(a), Box::new(b));
    let branch = |a, b| Expr::Branch(Box::new(Expr::Read(0)), Box::new(a), Box::new(b));
    let call = || Expr::Call(1, Box::new(lit()));
    let program = Program::compile(vec![
        Function {
            bindings: vec![],
            body: branch(branch(call(), add(lit(), lit())), add(call(), lit())),
        },
        Function {
            bindings: vec![],
            body: add(lit(), Expr::Read(0)),
        },
    ])
    .unwrap();
    emit(
        program.image().bodies.at(0).code,
        &[
            (".invoke,some true", ".invoke,some false"),
            (".invoke,some false", ".invoke,some true"),
            (".other,none,true", ".other,none,false"),
        ],
    );
    emit(program.image().bodies.at(1).code, &[]);
    // Limit tests for the control projection, independent of typing.
    emit(
        &[
            I::JumpUnless(4),
            I::Load(0),
            I::Load(0),
            I::Op(Op::Eq),
            I::Jump(5),
            I::Return,
        ],
        &[
            (".test 2", ".test 4"),
            (".jump 3", ".jump 1"),
            ("(true,true,true)", "(false,true,true)"),
            ("(true,true,true)", "(true,false,true)"),
            ("(true,true,true)", "(true,true,false)"),
        ],
    );
    for to in 1..=3 {
        emit(
            &[
                I::Jump(to),
                I::Load(0),
                I::Load(0),
                I::Op(Op::Eq),
                I::Return,
            ],
            &[],
        );
    }
    emit(
        &[I::Jump(1), I::Jump(2), I::Jump(3), I::Jump(4), I::Return],
        &[],
    );
    emit(&[], &[]);
    // Never ask vm::returns to chase an unchecked array.
    for code in [
        vec![I::Jump(0)],
        vec![I::JumpUnless(2), I::Return],
        vec![I::Return, I::Jump(0)],
        vec![I::Jump(usize::MAX)],
    ] {
        assert!(tape(&code, &mut sites).is_none());
        writeln!(
            file,
            "example : check {} none = true := by decide +kernel",
            wire(&code)
        )
        .unwrap();
    }
    assert!(tape(&[I::Invoke(0)], &mut sites).is_none());
    if let Some(path) = std::env::var_os("YULANG_JUMP_REPORT") {
        std::fs::write(path, file).unwrap();
    }
}

// Exercise actual Load operands and both continuations through the
// normal source compiler. A source-level "n" can read a previous
// binding, but cannot name the first temporary of the current pair.
#[test]
fn check_jump_source() {
    use crate::effect::nominal::syntax::Prelude;
    use crate::recursive::branch::vm::word::Fault;
    let prelude = Prelude::standard().unwrap();
    for (text, expected, needed) in [
        ("my n = 7\n7 + n", 14, 1),
        (
            "my f x = 7 + x\nif true: (if true: f 5 else: 1) else: 2",
            12,
            2,
        ),
        ("my f x = 7 + x\nif false: 2 else: (f 5) + 3", 15, 2),
        ("my f n = if n == 0: 7 else: f (n - 1)\nf 4", 7, 6),
    ] {
        let program = prelude.compile_program(text.into()).unwrap();
        let plan = WordPlan::prepare(&program, &[]).unwrap();
        assert!(
            plan.bodies
                .iter()
                .flatten()
                .any(|cmd| matches!(cmd, Cmd::Pair(..)))
        );
        for depth in 1..=needed {
            let mut machine = Machine {
                plan: &plan,
                image: program.image(),
                cells: Vec::new(),
                stack: Vec::new(),
                frames: Vec::new(),
            };
            let got = match machine.eval(0, depth) {
                Ok(v) => Outcome::Value(v.unpack()),
                Err(Fault::Timeout) => Outcome::Timeout,
                _ => panic!("invalid test execution: {text}"),
            };
            if depth == needed {
                assert_eq!(got, Outcome::Value(Value::Num(expected.into())));
            } else {
                assert_eq!(got, Outcome::Timeout);
            }
            assert_eq!(
                program.run(0, Value::Bit(false), depth),
                Some(Exit::Return(got))
            );
        }
    }
}
