//! Test-only observations of the original witness and prepared tape.
//! Scope identity here is the actual label, not the shared return key.
use super::{Driver, Step};
use crate::effect::nominal::syntax::Prelude;
use std::{cell::RefCell, fmt::Write};

thread_local! {
    static WITNESSES: RefCell<Option<Vec<Witness>>> = const { RefCell::new(None) };
}

#[derive(Clone)]
enum Op {
    Advance,
    Select(usize),
    Jump(usize),
    Unless(usize),
    Pending,
    Opaque,
}

impl Op {
    fn observe(step: &Step, prepared: bool) -> Self {
        match step {
            Step::Eval(_) | Step::EvalRange { .. } | Step::Set { .. } | Step::Primitive(_) => {
                Self::Advance
            }
            Step::Sum(_) if prepared => Self::Advance,
            Step::Select(batch) if prepared => Self::Select(batch.replay_width()),
            Step::Jump(to) if *to == usize::MAX => Self::Pending,
            Step::Jump(to) => Self::Jump(*to),
            Step::Unless { target, .. } => Self::Unless(*target),
            _ => Self::Opaque,
        }
    }

    fn lean(&self) -> String {
        match self {
            Self::Advance => ".advance".into(),
            Self::Select(n) => format!(".select {n}"),
            Self::Jump(to) => format!(".jump {to}"),
            Self::Unless(to) => format!(".unless {to}"),
            Self::Pending => ".pending".into(),
            Self::Opaque => ".opaque".into(),
        }
    }
}

#[derive(Clone)]
struct Witness {
    entry: usize,
    leave: usize,
    target: usize,
    owner: usize,
    labels: Vec<Vec<usize>>,
    original: Vec<Op>,
    prepared: Vec<Op>,
}

pub(super) fn observe(driver: &Driver<'_>, entry: usize, leave: usize, owner: usize) {
    WITNESSES.with_borrow_mut(|trace| {
        if let Some(trace) = trace {
            trace.push(Witness {
                entry,
                leave,
                target: driver.steps.len(),
                owner,
                labels: driver
                    .labels
                    .iter()
                    .map(|label| label.exits.clone())
                    .collect(),
                original: driver
                    .steps
                    .iter()
                    .map(|op| Op::observe(op, false))
                    .collect(),
                prepared: Vec::new(),
            });
        }
    })
}

impl Witness {
    fn emit(&self, proof: &mut String, accepted: bool) {
        let list = |ops: &[Op]| ops.iter().map(Op::lean).collect::<Vec<_>>().join(", ");
        writeln!(
            proof,
            "example : check ⟨{}, {}, {}, {}, {:?}, [{}], [{}]⟩ = {accepted} := by decide +kernel",
            self.entry,
            self.leave,
            self.target,
            self.owner,
            self.labels,
            list(&self.original),
            list(&self.prepared),
        )
        .unwrap();
    }
}

#[test]
fn check_strict_exit_replay() {
    let prelude = Prelude::standard().unwrap();
    let cases = [
        ("sub:\n    say 1\n    (return 7, {say 88; 9})", "7", "1\n"),
        (
            "sub:\n    say 1\n    {first: return 7, second: {say 88; 9}}",
            "7",
            "1\n",
        ),
        ("sub:\n    say 1\n    [return 7, {say 88; 9}]", "7", "1\n"),
        (
            "sub:\n    say 1\n    (sub: (return 7, {say 88; 9}), 4)",
            "(7, 4)",
            "1\n",
        ),
        (
            "my flag = 1 < 2\nsub:\n    my a = if flag:\n        say 11\n        1\n    else:\n        say 22\n        5\n    (return a, {say 99; 9})",
            "1",
            "11\n",
        ),
        (
            "my flag = 2 < 1\nsub:\n    my a = if flag:\n        say 11\n        1\n    else:\n        say 22\n        5\n    (return a, {say 99; 9})",
            "5",
            "22\n",
        ),
    ];
    let mut proof = String::from(
        "import Yulang.StrictExitPrefix\nopen Yulang.UnifiedInference.SubHandler.StrictExitPrefix\n",
    );
    let mut positives = 0;
    let mut alternate_label = false;
    let mut branching = 0;
    for (source, value, stdout) in cases {
        WITNESSES.set(Some(Vec::new()));
        let script = prelude
            .compile_script(source.into())
            .unwrap_or_else(|e| panic!("{source}: {e:?}"));
        let traces = WITNESSES.take().unwrap();
        let mut output = Vec::new();
        assert_eq!(script.run(&mut output, 128).unwrap(), [value]);
        assert_eq!(output, stdout.as_bytes());
        assert!(!traces.is_empty(), "{source}");
        for mut trace in traces {
            trace.prepared = script
                .steps
                .iter()
                .map(|op| Op::observe(op, true))
                .collect();
            assert!(
                matches!(trace.prepared.get(trace.leave), Some(Op::Jump(to)) if *to == trace.target)
            );
            trace.emit(&mut proof, true);
            positives += 1;

            let mut wrong_jump = trace.clone();
            wrong_jump.prepared[trace.leave] = Op::Jump(if trace.leave + 1 < trace.target {
                trace.leave + 1
            } else {
                trace.leave
            });
            wrong_jump.emit(&mut proof, false);
            if trace.entry < trace.leave {
                let mut wrong_source = trace.clone();
                wrong_source.original[trace.entry] = Op::Opaque;
                wrong_source.emit(&mut proof, false);
                let mut crossing_batch = trace.clone();
                crossing_batch.prepared[trace.entry] = Op::Select(trace.leave - trace.entry + 1);
                crossing_batch.emit(&mut proof, false);
            }
            if let Some(pc) =
                (trace.entry..trace.leave).find(|&pc| matches!(trace.original[pc], Op::Unless(_)))
            {
                let Op::Unless(target) = trace.original[pc] else {
                    unreachable!()
                };
                assert!(matches!(trace.prepared[pc], Op::Unless(to) if to == target));
                assert!((trace.entry..trace.leave).any(|i| {
                    matches!((&trace.original[i], &trace.prepared[i]), (Op::Jump(from), Op::Jump(to)) if from == to)
                }));
                let mut crosses = trace.clone();
                crosses.original[pc] = Op::Unless(trace.leave + 1);
                crosses.prepared[pc] = Op::Unless(trace.leave + 1);
                crosses.emit(&mut proof, false);
                let mut back = trace.clone();
                back.original[pc] = Op::Unless(pc);
                back.prepared[pc] = Op::Unless(pc);
                back.emit(&mut proof, false);
                let mut retargeted = trace.clone();
                retargeted.prepared[pc] = Op::Unless(if target == trace.leave {
                    pc + 1
                } else {
                    trace.leave
                });
                retargeted.emit(&mut proof, false);
                branching += 1;
            }
            if let Some(other) = (0..trace.labels.len()).find(|&i| i != trace.owner) {
                let mut wrong_label = trace.clone();
                wrong_label.owner = other;
                wrong_label.emit(&mut proof, false);
                alternate_label = true;
            }
        }
    }
    assert_eq!(positives, 6);
    assert_eq!(branching, 2);
    assert!(alternate_label, "a nested sub has distinct label ownership");
    // A return on one branch does not suppress the ordinary product on
    // the other branch, and does not produce a strict-exit certificate.
    WITNESSES.set(Some(Vec::new()));
    let conditional = prelude
        .compile_script(
            "pub sample(flag:bool) = sub:\n    ((if flag: return (7,9) else: 5), 2)\n(sample true, sample false)"
                .into(),
        )
        .unwrap();
    assert!(WITNESSES.take().unwrap().is_empty());
    assert_eq!(
        conditional.run(&mut Vec::new(), 128).unwrap(),
        ["((7, 9), (5, 2))"]
    );
    if let Some(path) = std::env::var_os("YULANG_STRICT_EXIT_REPORT") {
        std::fs::write(path, proof).unwrap();
    }
}
