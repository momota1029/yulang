//! Encode raw arrays, never a pre-expanded version of a closure or continuation.
use super::*;
use crate::effect::bytecode::measure::{self, Action, word};
use std::fmt::Write;

pub(crate) const DIMS: usize = 5;

fn wall(b: &super::super::Boundary) -> String {
    use super::super::Boundary::{Protect, Release};
    let (how, i, allows) = match b {
        Protect(i, p) => ("protect", i, p),
        Release(i, p) => ("release", i, p),
    };
    assert!(*i < DIMS);
    let grant = match allows {
        Hidden => "(some [])".to_owned(),
        Glob => "none".to_owned(),
        Only(xs) => format!("(some {xs:?})"),
    };
    format!(".{how} ⟨{i},by decide⟩ (Physical.Routing.permission {grant})")
}

fn lower(op: &Op) -> String {
    match op {
        Var(i) => format!(".var {i}"),
        Lit(w) => format!(".lit ({})", word(w)),
        Lam(x) => format!(".lam {x}"),
        App(x, y) => format!(".app {x} {y}"),
        LetE(x, y) => format!(".letE {x} {y}"),
        Branch(x, y, z) => format!(".branch {x} {y} {z}"),
        Pair(x, y) => format!(".pair {x} {y}"),
        Fst(x) => format!(".fst {x}"),
        Snd(x) => format!(".snd {x}"),
        EmptyRecord => ".emptyRecord".to_owned(),
        Record(i, x, y) => format!(".record {i} {x} {y}"),
        Field(i, x) => format!(".field {i} {x}"),
        Variant(i, x) => format!(".variant {i} {x}"),
        Request(k, x) => format!(".request {k:?} {x}"),
        Boundary(b, x) => format!(".boundary ({}) {x}", wall(b)),
        Handler(k, x, y, z) => format!(".handler {k:?} {x} {y} {z}"),
    }
}

fn cells(ops: &[Op]) -> String {
    ops.iter().map(lower).collect::<Vec<_>>().join(",")
}

fn report_load(proof: &mut String, ops: &[Op]) {
    let mut count = 0;
    let error = match Term::load(ops.to_vec(), || count += 1) {
        Ok(_) => "none".to_string(),
        Err(CodeError::Empty) => "some .empty".to_string(),
        Err(CodeError::Forward { parent, child }) => format!("some (.forward {parent} {child})"),
    };
    assert!(count <= 3 * ops.len());
    writeln!(proof, "example : Decoder.load (n := {DIMS}) (Key := Nat × Nat) #[{}] = ({error},{count}) := by decide +kernel",cells(ops)).unwrap();
}

pub(crate) fn encode(p: &Program) -> String {
    let entries = p
        .entries()
        .iter()
        .map(|a| format!("Replay.address #[{}] (by decide +kernel)", cells(a.cells())))
        .collect::<Vec<_>>();
    format!("Replay.entry #[{}] (by decide +kernel)", entries.join(","))
}

fn compare<'p>(
    name: &str,
    proof: &mut String,
    libs: &'p [Program],
    prog: &'p Program,
    extras: &[Item<'p>],
    extra: usize,
    actions: &[Action],
) {
    for code in libs.iter().chain([prog]) {
        for term in code.entries() {
            report_load(proof, term.cells());
        }
    }
    let library = libs.iter().map(encode).collect::<Vec<_>>().join(",");
    let args = extras
        .iter()
        .map(|x| format!(".value ({})", measure::item(x)))
        .collect::<Vec<_>>()
        .join(",");
    let code = encode(prog);
    let runtime = format!("vm{name}");
    let state = format!("begin{name}");
    writeln!(
        proof,
        "private def {runtime} : Bytecode.Runtime {DIMS} (Nat × Nat) := Replay.prepare #[{library}]"
    )
    .unwrap();
    writeln!(
        proof,
        "private def {state} := Replay.start {runtime} ({code}) [{args}]"
    )
    .unwrap();
    let vm = Runtime::new(libs);
    let s = vm.start(prog, extras.iter().cloned().map(Job::value).collect());
    let mut inputs = actions.iter();
    let trace = measure::measure(
        &vm,
        s,
        DIMS,
        |h| {
            if matches!(h, Pulse::Step(_)) {
                None
            } else {
                inputs.next().cloned()
            }
        },
        extra,
        64,
    );
    assert_eq!(inputs.len(), 0, "unreached input in {name}");
    trace.write(proof, name, DIMS, &runtime, &state);
    writeln!(proof,"example := (Physical.Trace.checked_start {runtime} _ _ turns{name} log{name}).mp trace{name}").unwrap();
    writeln!(
        proof,
        "example := (Physical.Eager.start_iff {runtime} _ _ turns{name} log{name}).mp trace{name}"
    )
    .unwrap();
    writeln!(
        proof,
        "example := (Bytecode.Replay.native {runtime} _ [{args}] turns{name} log{name} \
         (by decide +kernel) (by decide +kernel)).mp trace{name}"
    )
    .unwrap();
}

#[test]
fn compare_addressed_machine() {
    use super::super::Boundary::{Protect, Release};
    use crate::interval::Rational;
    let mut proof = String::from(
        "import Yulang.WindowByteSparse\nimport Yulang.WindowByteWordPort\nimport Yulang.WindowByteValidate\nopen Yulang.UnifiedInference.ArrowPackets.Windows\nopen Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode\n",
    );
    // Check the loader on inadmissible forward or missing edges too.
    for ops in [
        vec![],
        vec![num(3), App(0, 1)],
        vec![Snd(2)],
        vec![unit(), Handler(A, 0, 2, 0)],
        vec![unit(), Var(240), Branch(0, 1, 7), App(5, 2)],
        vec![unit(), Record(73, 5, 6), LetE(9, 3)],
    ] {
        report_load(&mut proof, &ops);
        let encoded = cells(&ops);
        assert!(Term::new(ops).is_err());
        writeln!(proof,"example : ¬ Replay.valid (n := {DIMS}) (Key := Nat × Nat) #[{encoded}] := by decide +kernel").unwrap();
    }
    let check = |name: &str, body: &Program, extra, actions: &[Action], proof: &mut String| {
        compare(name, proof, &[], body, &[], extra, actions)
    };
    check("Multi", &multi(), 3, &[], &mut proof);
    let with_signs = weighted();
    check("Signed", &with_signs, 2, &[], &mut proof);
    let left = program(with_signs.entries()[0].cells()[..9].to_vec());
    check("Partial", &left, 0, &[Action::Answer(int(-84))], &mut proof);
    let shallow = program(vec![
        unit(),
        Request(A, 0),
        Pair(1, 1),
        Var(0),
        Var(1),
        num(11),
        App(4, 5),
        Handler(A, 2, 3, 6),
    ]);
    check(
        "Shallow",
        &shallow,
        4,
        &[Action::Answer(int(6))],
        &mut proof,
    );
    let resume = program(vec![
        unit(),
        Request(A, 0),
        Pair(1, 1),
        Var(0),
        Var(1),
        Handler(A, 2, 3, 4),
    ]);
    check(
        "Escape",
        &resume,
        8,
        &[Action::Result(int(25)), Action::Answer(int(5))],
        &mut proof,
    );
    let payload = program(vec![Var(0), Lam(0), Request(A, 1)]);
    check(
        "Payload",
        &payload,
        0,
        &[Action::Payload(int(13))],
        &mut proof,
    );
    check(
        "Resume",
        &payload,
        1,
        &[Action::Resume(Word::Unit)],
        &mut proof,
    );
    check(
        "Illegal",
        &payload,
        18,
        &[Action::Result(int(0))],
        &mut proof,
    );
    let locals = program(vec![Var(0), bit(true), App(0, 1)]).group(
        Term::new(vec![
            Var(0),
            Var(1),
            bit(false),
            App(1, 2),
            num(81),
            Branch(0, 3, 4),
            Lam(5),
        ])
        .unwrap(),
    );
    check("Group", &locals, 0, &[], &mut proof);
    let product = program(vec![
        num(-5),
        unit(),
        Pair(0, 1),
        Fst(2),
        Snd(2),
        Pair(4, 3),
        EmptyRecord,
        Record(17, 5, 6),
        Field(17, 7),
        Var(0),
        Variant(99, 9),
        LetE(8, 10),
    ]);
    check("Product", &product, 2, &[], &mut proof);
    let rational = Word::Scalar(Value::Rat(Rational::new((-45).into(), 7.into()).unwrap()));
    let data = program(vec![
        Lit(rational),
        Lit(Word::Scalar(Value::Float(0xfff0000000000001))),
        Pair(0, 1),
    ]);
    check("Bits", &data, 10, &[], &mut proof);
    let flags = program(vec![
        unit(),
        Request(B, 0),
        Boundary(Release(1, Only(vec![B.0])), 1),
        Boundary(Protect(2, Only(vec![A.0])), 2),
    ]);
    check("Permissions", &flags, 2, &[], &mut proof);
    check("Stuck", &program(vec![Var(7)]), 16, &[], &mut proof);
    let call = program(vec![Var(0), Var(1), App(0, 1)]);
    compare(
        "Abort",
        &mut proof,
        &[],
        &call,
        &[
            Item::abort(),
            Item::word(Word::Scalar(Value::Text("停止🪟".into()))),
        ],
        0,
        &[Action::Answer(int(1))],
    );
    compare(
        "Malformed",
        &mut proof,
        &[],
        &call,
        &[Item::abort(), Item::word(Word::Unit)],
        1,
        &[],
    );
    let lib = [
        program(vec![
            Var(0),
            Var(2),
            bit(false),
            App(1, 2),
            num(80),
            Branch(0, 3, 4),
        ]),
        program(vec![
            Var(0),
            Var(1),
            bit(false),
            App(1, 2),
            num(82),
            Branch(0, 3, 4),
        ]),
    ];
    compare(
        "Global",
        &mut proof,
        &lib,
        &program(vec![Var(0), bit(true), App(0, 1)]),
        &[],
        1,
        &[],
    );
    compare(
        "External",
        &mut proof,
        &lib,
        &program(vec![Var(2)]),
        &[Item::external(int(1))],
        7,
        &[Action::Result(Word::Scalar(Value::Bit(false)))],
    );
    compare(
        "BadIndex",
        &mut proof,
        &lib,
        &program(vec![Var(2)]),
        &[Item::external(int(42))],
        2,
        &[Action::Result(int(8))],
    );
    // A nonterminating recursive call must agree at every measured turn.
    let cycle = [program(vec![Var(1), Var(0), App(0, 1)])];
    compare(
        "Loop",
        &mut proof,
        &cycle,
        &program(vec![Var(0), unit(), App(0, 1)]),
        &[],
        0,
        &[],
    );
    if let Some(file) = std::env::var_os("YULANG_WINDOW_REPORT") {
        std::fs::write(file, proof).unwrap();
    }
}
