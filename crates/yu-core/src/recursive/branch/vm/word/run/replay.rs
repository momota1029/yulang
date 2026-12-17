//! Full rows from the image and actual plan being executed by the CLI
//! path. Capture only in the dedicated test, never in production.
use super::*;
use crate::effect::nominal::syntax::{Prelude, script::RunError};
use crate::recursive::branch::{Arithmetic, Instruction as I, Union};
use std::cell::RefCell;
use std::fmt::Write;

fn list<T>(rows: &[T], f: impl Fn(&T) -> String) -> String {
    format!("#[{}]", rows.iter().map(f).collect::<Vec<_>>().join(","))
}

fn text(v: &str) -> String {
    let chars = v
        .chars()
        .map(|c| format!("Char.ofNat {}", c as u32))
        .collect::<Vec<_>>();
    format!("(String.ofList [{}])", chars.join(","))
}

fn value(v: &Value) -> String {
    match v {
        Value::Num(i) => format!("(.num ({i}))"),
        Value::Bit(b) => format!("(.bit {b})"),
        Value::Text(s) => format!("(.text {})", text(s)),
        Value::Rat(q) => format!("(.rat (mkRat ({}) {}))", q.0.numer(), q.0.denom()),
        Value::Float(bits) => format!("(.float (Yulang.Binary64.ofWord {bits}))"),
    }
}

fn word(w: &Word) -> String {
    match w {
        Word::Small(i) => format!("(.small ({i}))"),
        Word::Bit(b) => format!("(.bit {b})"),
        Word::Boxed(v) => format!("(.boxed {})", value(v)),
    }
}

fn arithmetic(a: Arithmetic) -> &'static str {
    match a {
        Arithmetic::Add => ".add",
        Arithmetic::Sub => ".sub",
        Arithmetic::Mul => ".mul",
        Arithmetic::Div => ".div",
        Arithmetic::Eq => ".eq",
        Arithmetic::Less => ".less",
        Arithmetic::Greater => ".greater",
    }
}

fn op(o: Op) -> String {
    match o {
        Op::TextEq => ".textEq".into(),
        Op::TextLess => ".textLess".into(),
        Op::TextGreater => ".textGreater".into(),
        Op::Rational(a) => format!("(.prim (.rational {}))", arithmetic(a)),
        Op::Real(a) => format!("(.prim (.real {}))", arithmetic(a)),
        Op::Add => "(.prim .add)".into(),
        Op::Sub => "(.prim .sub)".into(),
        Op::Mul => "(.prim .mul)".into(),
        Op::Eq => "(.prim .eq)".into(),
        Op::Greater => "(.prim .greater)".into(),
        Op::Less => "(.prim .less)".into(),
        Op::Div => "(.prim .div)".into(),
        Op::Append => "(.prim .append)".into(),
    }
}

fn cast(to: Base) -> String {
    format!(".unary (.cast ⟨{},{}⟩)", to == Base::Float, to == Base::Rat)
}

fn raw(i: &I) -> String {
    match i {
        I::Push(v) => format!(".get (.literal {})", value(v)),
        I::Load(i) => format!(".get (.local {i})"),
        I::Capture(i) => format!(".get (.cell {i})"),
        I::Op(o) => format!(".binary {}", op(*o)),
        I::Jump(to) => format!(".jump {to}"),
        I::JumpUnless(to) => format!(".test {to}"),
        I::Invoke(slot) => format!(".invoke {slot}"),
        I::Return => ".ret".into(),
        I::Stop => ".unary .stop".into(),
        I::Display => ".unary .display".into(),
        I::Cast(to) => cast(*to),
        _ => panic!("unsupported instruction in scalar plan"),
    }
}

fn src(x: &Source) -> String {
    match x {
        Source::Cell(i) => format!("(.cell {i})"),
        Source::Local(i) => format!("(.local {i})"),
        Source::Literal(w) => format!("(.literal {})", word(w)),
    }
}

fn actual(cmd: &Cmd) -> String {
    match cmd {
        Cmd::Get(x) => format!(".get {}", src(x)),
        Cmd::Pair(x, y, o) => format!(".pair {} {} {}", src(x), src(y), op(*o)),
        Cmd::Op(o) => format!(".binary {}", op(*o)),
        Cmd::Jump(to) => format!(".jump {to}"),
        Cmd::Unless(to) => format!(".test {to}"),
        Cmd::Invoke { slot, tail } => format!(".invoke {slot} {tail}"),
        Cmd::Return => ".ret".into(),
        Cmd::Stop => ".unary .stop".into(),
        Cmd::Display => ".unary .display".into(),
        Cmd::Cast(to) => cast(*to),
    }
}

fn mask(u: Union) -> String {
    let kinds = [Base::Int, Base::Bool, Base::Str, Base::Rat, Base::Float];
    let names = kinds
        .into_iter()
        .filter(|a| u.contains(*a))
        .map(|a| format!(".{}", a.name()))
        .collect::<Vec<_>>();
    format!("[{}]", names.join(","))
}

fn entry(e: &Option<Entry>) -> String {
    let Some(e) = e else { return "none".into() };
    assert!(e.nominal.is_none());
    format!(
        "some ⟨{},{}⟩",
        mask(e.returns),
        list(&e.calls, usize::to_string)
    )
}

pub(in super::super) fn signatures(program: &Program) {
    TRACE.with_borrow_mut(|slot| {
        let Some(t) = slot else { return };
        let image = program.image();
        let profiles = (0..image.public())
            .map(|i| {
                let s = program.signature(i).unwrap();
                format!("⟨{},{},{}⟩", mask(s.upper), mask(s.lower), s.forwards)
            })
            .collect::<Vec<_>>();
        t.public = image.public();
        t.signatures = format!("{} #[{}]", image.initializers, profiles.join(","));
    });
}

fn file(m: &Machine<'_>) -> String {
    assert_eq!(STRIDE, 6);
    assert_eq!(SWITCH, 5);
    assert_eq!(m.image.bodies.len(), m.plan.bodies.len());
    let rows = m
        .image
        .bodies
        .iter()
        .enumerate()
        .map(|(i, b)| {
            format!(
                "⟨{},{},{}⟩",
                list(&b.code, raw),
                list(&b.entries, entry),
                list(&m.plan.bodies[i], actual)
            )
        })
        .collect::<Vec<_>>();
    format!("#[{}]", rows.join(",\n"))
}

#[derive(Default)]
struct Trace {
    file: String,
    signatures: String,
    samples: Vec<String>,
    initializers: Vec<(usize, String)>,
    public: usize,
    count: usize,
}

thread_local! {
    static TRACE: RefCell<Option<Trace>> = const { RefCell::new(None) };
}

#[derive(Default)]
pub(super) struct Counter(pub(super) usize);

impl Drop for Counter {
    fn drop(&mut self) {
        TRACE.with_borrow_mut(|slot| {
            if let Some(t) = slot {
                t.count = self.0;
            }
        });
    }
}

pub(super) fn record(m: &Machine<'_>, body: usize, depth: usize, result: &Result<Word, Fault>) {
    TRACE.with_borrow_mut(|slot| {
        let Some(t) = slot else { return };
        if t.file.is_empty() {
            t.file = file(m);
        }
        let out = match result {
            Ok(w) => format!("(.ok {})", value(&w.clone().unpack())),
            Err(Fault::Abort(msg)) => format!("(.abort {})", text(msg)),
            Err(Fault::Timeout) => ".timeout".into(),
            Err(Fault::Invalid) => panic!("invalid scalar image"),
        };
        // The initializer shortcut consumes no dispatches in Rust.
        // Two logical commands cover it in the full machine.
        let budget = depth.checked_sub(1).unwrap();
        let limit = std::mem::take(&mut t.count).max(2);
        t.initializers
            .push((body, list(&m.cells, |w| format!(".{}", w.kind().name()))));
        t.samples.push(format!(
            "⟨{body},{budget},{},{limit},{out}⟩",
            list(&m.cells, word)
        ));
    })
}

fn changed(s: &str, from: &str, to: &str) -> String {
    let out = s.replacen(from, to, 1);
    assert_ne!(s, out, "missing operand {from}");
    out
}

#[test]
fn check_jump_script() {
    let prelude = Prelude::standard().unwrap();
    let mut proof =
        String::from("import Yulang.JumpContract\nopen Yulang.Jump.VM Yulang.Jump.VM.Replay\n");
    let cases = [
        ("my n = 7\nn + 1", 65536, Ok("8")),
        ("my f n = if n == 0: 4 else: f (n - 1)\nf 2", 65536, Ok("4")),
        (
            "my f n = if n == 0: 4 else: f (n - 1)\nf 2",
            2,
            Err("timeout"),
        ),
        (
            "my f x = x + 1\nmy g x = f x * f (x - 1)\ng 4",
            65536,
            Ok("20"),
        ),
        (
            "my x = 9223372036854775807 + 1\nx - 1",
            65536,
            Ok("9223372036854775807"),
        ),
        ("my x = 1 + 2\nx / 0", 65536, Err("division by zero")),
        (
            "my f n = if n == 0: 1 else: f (n - 1) + 2\nf 3",
            65536,
            Ok("7"),
        ),
        (
            "my f n = if n == 0: 1 else: f (n - 1) + 2\nf 3",
            3,
            Err("timeout"),
        ),
        (
            "my keep x = if 7 == 7: x else: keep x\nkeep 8",
            65536,
            Ok("8"),
        ),
    ];
    for (i, (source, depth, expect)) in cases.into_iter().enumerate() {
        let script = prelude.compile_at(source.into(), None, false).unwrap();
        TRACE.with_borrow_mut(|t| *t = Some(Trace::default()));
        let result = script.run_with_args(&mut Vec::new(), depth, Default::default(), &[]);
        let t = TRACE.with_borrow_mut(|t| t.take().unwrap());
        match result {
            Ok(v) => assert_eq!(Ok(v.join(",").as_str()), expect),
            Err(RunError::Timeout) => assert_eq!(Err("timeout"), expect),
            Err(RunError::Abort(msg)) => assert_eq!(Err(msg.as_ref()), expect),
            Err(_) => panic!("unexpected failure: {source}"),
        }
        assert!(!t.samples.is_empty(), "WordPlan not selected: {source}");
        writeln!(proof, "def rows{i} : File := {}", t.file).unwrap();
        writeln!(proof, "theorem valid{i} : check rows{i} = true := by decide +kernel\nexample := @all_inputs rows{i} valid{i}").unwrap();
        writeln!(
            proof,
            "theorem inferred{i} : signatures rows{i} {} = true := by decide +kernel\nexample := Typing.public_safe valid{i} inferred{i} (by decide +kernel)",
            t.signatures
        )
        .unwrap();
        if i == 0 {
            for (old, new) in [
                ("(.num (7))", "(.num (8))"),
                ("(.small (7))", "(.small (6))"),
                ("(.small (7))", "(.boxed (.num 7))"),
                ("(.prim .add)", "(.prim .sub)"),
            ] {
                writeln!(
                    proof,
                    "example : check {} = false := by decide +kernel",
                    changed(&t.file, old, new)
                )
                .unwrap();
            }
            let result = changed(&t.samples[0], "(.num (8))", "(.num (9))");
            writeln!(
                proof,
                "example : sample rows{i} {result} = false := by decide +kernel"
            )
            .unwrap();
            let bad = changed(&t.file, "[.int]", "[.str]");
            writeln!(
                proof,
                "example : sample {bad} {} = false := by decide +kernel",
                t.samples[0]
            )
            .unwrap();
        }
        if i == 1 {
            let bad = changed(&t.file, ".invoke 0 true", ".invoke 0 false");
            writeln!(proof, "example : check {bad} = false := by decide +kernel").unwrap();
            let bad = changed(&t.file, "#[6]", "#[99]");
            writeln!(
                proof,
                "example : sample {bad} {} = false := by decide +kernel",
                t.samples[0]
            )
            .unwrap();
            let bad = changed(&t.signatures, "[.int]", "[]");
            writeln!(
                proof,
                "example : signatures rows{i} {bad} = false := by decide +kernel"
            )
            .unwrap();
        }
        if i == 6 {
            assert!(t.file.contains(".invoke 0 false"));
        }
        if i == 4 {
            let (body, tags) = &t.initializers[1];
            let bad = changed(tags, ".int", ".str");
            writeln!(
                proof,
                "example : Typing.initializer rows{i} {} {body} {bad} = false := by decide +kernel",
                t.public
            )
            .unwrap();
        }
        if i == 8 {
            // The recursive arm never runs on this input. Its callee
            // tag, local addresses and return type must still be checked.
            for (old, new) in [
                (".local 0", ".local 8"),
                (".invoke 0", ".invoke 9"),
                (".prim .eq", ".prim .sub"),
                ("#[6]", "#[7]"),
                ("[.bool],#[7]", "[.int],#[7]"),
            ] {
                let bad = changed(&t.file, old, new);
                writeln!(
                    proof,
                    "example : Typing.check ⟨{bad},#[],List.range {}⟩ = false := by decide +kernel",
                    t.public
                )
                .unwrap();
            }
            let bad = changed(&t.signatures, ",true⟩", ",false⟩");
            writeln!(
                proof,
                "example : signatures rows{i} {bad} = false := by decide +kernel"
            )
            .unwrap();
        }
        for (body, tags) in &t.initializers {
            writeln!(
                proof,
                "example := Typing.initializer_safe valid{i} {} {body} {tags} (by decide +kernel)",
                t.public
            )
            .unwrap();
        }
        for s in &t.samples {
            writeln!(
                proof,
                "example := @observed rows{i} valid{i} {s} (by decide +kernel)"
            )
            .unwrap();
        }
    }
    if let Some(path) = std::env::var_os("YULANG_JUMP_SCRIPT") {
        std::fs::write(path, proof).unwrap();
    }
}
