//! Test-only observations of the original witness and prepared tape.
//! Scope identity here is the actual label, not the shared return key.
use super::{Driver, Event, Step, lists};
use crate::effect::nominal::syntax::Prelude;
use std::{cell::RefCell, fmt::Write};

mod list_selection;
mod row_columns;

thread_local! {
    static WITNESSES: RefCell<Option<Vec<Witness>>> = const { RefCell::new(None) };
}

#[derive(Clone)]
enum Op {
    Advance,
    ListLength,
    ListAlias(usize, usize),
    ListPack(usize, Vec<usize>, &'static str),
    RowColumn(&'static str, usize, Vec<usize>),
    Select(usize),
    ListSelect(usize, usize, usize, usize),
    ListSelectBatch(usize, usize, Vec<(usize, usize)>),
    Jump(usize),
    Unless(usize),
    Pending,
    Opaque,
}

impl Op {
    fn observe(step: &Step, publish: &[Event], prepared: bool) -> Self {
        match step {
            Step::Eval(_) | Step::EvalRange { .. } | Step::Set { .. } | Step::Primitive(_) => {
                Self::Advance
            }
            step if lists::is_length_read(step) => Self::ListLength,
            Step::Sum(_) | Step::Assign(_) | Step::Binary(_) if prepared => Self::Advance,
            Step::Select(batch) if prepared => {
                if let Some((test, first, fields)) = batch.replay_list_fields() {
                    Self::ListSelectBatch(test, first, fields)
                } else {
                    batch
                        .replay_scalar_width()
                        .map_or(Self::Opaque, Self::Select)
                }
            }
            step if let Some((test, to, yes, no)) = lists::plain_selection(step, publish) => {
                Self::ListSelect(test, to, yes, no)
            }
            Step::Jump(to) if *to == usize::MAX => Self::Pending,
            Step::Jump(to) => Self::Jump(*to),
            Step::Unless { target, .. } => Self::Unless(*target),
            step if let Some((to, from, kind)) = lists::pack_replay(step) => {
                Self::ListPack(to, from, kind)
            }
            step if let Some((to, op)) = lists::row_column(step) => {
                let kind = match &op {
                    lists::RowColumn::Lengths(_) => "lengths",
                    lists::RowColumn::Append(_) => "append",
                    lists::RowColumn::Concat(_) => "concat",
                };
                Self::RowColumn(kind, to, op.sources().to_vec())
            }
            step => lists::plain_alias(step)
                .map_or(Self::Opaque, |(to, from)| Self::ListAlias(to, from)),
        }
    }

    fn lean(&self) -> String {
        match self {
            Self::Advance => ".advance".into(),
            Self::ListLength => ".listLength".into(),
            Self::ListPack(to, from, kind) => format!(".listPack {to} {from:?} .{kind}"),
            Self::RowColumn(kind, to, inputs) => format!(".rowColumn .{kind} {to} {inputs:?}"),
            Self::ListAlias(to, from) => format!(".listAlias {to} {from}"),
            Self::ListSelect(test, to, yes, no) => format!(".listSelect {test} {to} {yes} {no}"),
            Self::ListSelectBatch(test, first, fields) => {
                format!(".listSelectBatch {test} {first} {fields:?}")
            }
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
            trace.push(Witness::capture(driver, entry, leave, owner));
        }
    });
}

impl Witness {
    fn capture(driver: &Driver<'_>, entry: usize, leave: usize, owner: usize) -> Self {
        Self {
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
                .map(|op| Op::observe(op, &driver.publish, false))
                .collect(),
            prepared: Vec::new(),
        }
    }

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

fn altered_pack(code: &Witness, live: impl Iterator<Item = usize>, kind: &str) -> Witness {
    let (pc, to, inputs) = live
        .filter_map(|pc| match &code.original[pc] {
            Op::ListPack(to, inputs, "generic") => Some((pc, *to, inputs)),
            _ => None,
        })
        .next()
        .expect("a real flat list construction lies on the exit path");
    assert!(matches!(&code.prepared[pc],
        Op::ListPack(dst, sources, actual) if *dst == to && sources == inputs && *actual == kind));
    let mut altered = code.clone();
    let mut wrong = inputs.clone();
    if wrong.len() > 1 {
        assert_ne!(wrong[0], wrong[1]);
        wrong.swap(0, 1);
        altered.prepared[pc] = Op::ListPack(to, wrong, "generic");
    } else if let Some(src) = wrong.first_mut() {
        *src += 1;
        altered.prepared[pc] = Op::ListPack(to, wrong, "generic");
    } else {
        altered.prepared[pc] = Op::ListPack(to + 1, wrong, "generic");
    }
    altered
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
                .read()
                .iter()
                .map(|op| Op::observe(op, &script.publish, true))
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
    WITNESSES.set(Some(Vec::new()));
    let script = prelude.compile_script(
        "my flag = 2 < 1\nmy xs = if flag: [] else: [4]\nsub:\n    say 8\n    (return xs, {say 99; 9})".into()
    ).unwrap();
    let mut traces = WITNESSES.take().unwrap();
    assert_eq!(traces.len(), 1);
    let mut trace = traces.pop().unwrap();
    let mut out = Vec::new();
    assert_eq!(script.run(&mut out, 128).unwrap(), ["[4]"]);
    assert_eq!(out, b"8\n");
    trace.prepared = script
        .steps
        .read()
        .iter()
        .map(|op| Op::observe(op, &script.publish, true))
        .collect();
    let (pc, to, from) = (trace.entry..trace.leave)
        .find_map(|pc| match trace.original[pc] {
            Op::ListAlias(to, from) => Some((pc, to, from)),
            _ => None,
        })
        .expect("a real list snapshot must lie inside the exit prefix");
    assert!(matches!(trace.prepared[pc], Op::ListAlias(dst, src) if dst == to && src == from));
    trace.emit(&mut proof, true);
    trace.prepared[pc] = Op::ListAlias(to, from + 1);
    trace.emit(&mut proof, false);
    for (literal, kind) in [
        ("[]", "generic"),
        ("[1]", "generic"),
        ("[1, 2]", "ints"),
        ("[1.0, 2.0]", "floats"),
    ] {
        WITNESSES.set(Some(Vec::new()));
        let script = prelude
            .compile_script(
                format!("sub:\n    say 8\n    (return {literal}, {{say 99; 9}})").into(),
            )
            .unwrap_or_else(|e| panic!("{literal}: {e:?}"));
        let mut traces = WITNESSES.take().unwrap();
        assert_eq!(traces.len(), 1);
        let mut trace = traces.pop().unwrap();
        let mut out = Vec::new();
        assert_eq!(script.run(&mut out, 128).unwrap(), [literal]);
        assert_eq!(out, b"8\n");
        trace.prepared = script
            .steps
            .read()
            .iter()
            .map(|op| Op::observe(op, &script.publish, true))
            .collect();
        let altered = altered_pack(&trace, trace.entry..trace.leave, kind);
        trace.emit(&mut proof, true);
        altered.emit(&mut proof, false);
        if literal == "[]" || literal == "[1]" {
            let (pc, to, sources) = (trace.entry..trace.leave)
                .find_map(|pc| match &trace.original[pc] {
                    Op::ListPack(to, slots, "generic") => Some((pc, *to, slots.clone())),
                    _ => None,
                })
                .expect("the small pack is in the live prefix");
            let mut specialized = trace.clone();
            specialized.prepared[pc] = Op::ListPack(to, sources, "ints");
            specialized.emit(&mut proof, false);
        }
    }
    row_columns::check(&prelude, &mut proof);
    list_selection::check(&prelude, &mut proof);
    check_owned_exit_cuts(&prelude, &mut proof);
    if let Some(path) = std::env::var_os("YULANG_STRICT_EXIT_REPORT") {
        std::fs::write(path, proof).unwrap();
    }
}

#[derive(Clone)]
struct CutWitness {
    code: Witness,
    exits: Vec<usize>,
    live: Vec<usize>,
}

thread_local! {
    static CUTS: RefCell<Option<Vec<CutWitness>>> = const { RefCell::new(None) };
}

pub(super) fn observe_cut(driver: &Driver<'_>, entry: usize, owner: usize, safe: &[bool]) {
    CUTS.with_borrow_mut(|trace| {
        if let Some(trace) = trace {
            let exits = driver.labels[owner].exits.clone();
            let last = *exits.last().expect("cut has an owned exit");
            trace.push(CutWitness {
                code: Witness::capture(driver, entry, last, owner),
                exits,
                live: safe
                    .iter()
                    .enumerate()
                    .filter_map(|(i, ok)| ok.then_some(entry + i))
                    .collect(),
            });
        }
    });
}

impl CutWitness {
    fn emit(&self, proof: &mut String, accepted: bool) {
        let list = |ops: &[Op]| ops.iter().map(Op::lean).collect::<Vec<_>>().join(", ");
        let code = &self.code;
        writeln!(
            proof,
            "example : Cut.check ⟨{}, {}, {}, {}, {:?}, {:?}, {:?}, [{}], [{}]⟩ = {accepted} := by decide +kernel",
            code.entry,
            code.leave,
            code.target,
            code.owner,
            self.exits,
            self.live,
            code.labels,
            list(&code.original),
            list(&code.prepared),
        )
        .unwrap();
    }
}

fn check_owned_exit_cuts(prelude: &Prelude, proof: &mut String) {
    let conditional = [("1 < 2", "1"), ("2 < 1", "5")].map(|(test, value)| {
        (
            format!(
                "my flag = {test}\nsub:\n    say 8\n    ((if flag: return 1 else: return 5), {{say 99; 9}})"
            ),
            value,
            2,
        )
    });
    let cases = [("0", "1"), ("1", "2"), ("2", "5")].map(|(n, value)| {
        (
            format!(
                "my n = {n} + 0\nsub:\n    say 8\n    ((case n: 0 -> return 1, 1 -> return 2, _ -> return 5), {{say 99; 9}})"
            ),
            value,
            3,
        )
    });
    let tuple_cases = [("0", "1"), ("2", "5")].map(|(n, value)| {
        (
            format!(
                "my n = {n} + 0\nsub:\n    say 8\n    ((case (n,0): (0,_) -> return 1, _ -> return 5), {{say 99; 9}})"
            ),
            value,
            2,
        )
    });
    let record_cases = [("0", "1"), ("2", "5")].map(|(n, value)| {
        (
            format!(
                "my n = {n} + 0\nsub:\n    say 8\n    ((case {{x: n, y: 0}}: {{x: 0, y: _}} -> return 1, _ -> return 5), {{say 99; 9}})"
            ),
            value,
            2,
        )
    });
    let list_cases = [("1 < 2", "1"), ("2 < 1", "5")].map(|(test, value)| {
        (
            format!(
                "my flag = {test}\nmy xs = if flag: [] else: [4]\nsub:\n    say 8\n    ((case xs: [] -> return 1, _ -> return 5), {{say 99; 9}})"
            ),
            value,
            2,
        )
    });
    let boolean_cases = [("1 < 2", "1"), ("2 < 1", "5")].map(|(test, value)| {
        (
            format!(
                "my b = {test}\nsub:\n    say 8\n    ((case b: true if (2 < 1) -> return 3, true -> return 1, false -> return 5), {{say 99; 9}})"
            ),
            value,
            3,
        )
    });
    let alias_case = [(
        "my flag = 2 < 1\nmy xs = if flag: [] else: [4]\nsub:\n    say 8\n    ((if flag: return xs else: return xs), {say 99; 9})".to_owned(),
        "[4]",
        2,
    )];
    let pack_case = [(
        "my flag = 1 < 2\nmy xs = if flag: [] else: [4]\nsub:\n    say 8\n    ((case xs: [] -> return [1], ys -> return ys), {say 99; 9})".to_owned(),
        "[1]",
        2,
    )];
    for (source, value, exits) in conditional
        .into_iter()
        .chain(cases)
        .chain(tuple_cases)
        .chain(record_cases)
        .chain(list_cases)
        .chain(boolean_cases)
        .chain(alias_case)
        .chain(pack_case)
    {
        CUTS.set(Some(Vec::new()));
        let script = prelude
            .compile_script(source.clone().into())
            .unwrap_or_else(|e| panic!("{source}: {e:?}"));
        let mut out = Vec::new();
        assert_eq!(script.run(&mut out, 128).unwrap(), [value]);
        assert_eq!(out, b"8\n");
        let traces = CUTS.take().unwrap();
        assert_eq!(traces.len(), 1);
        let mut trace = traces.into_iter().next().unwrap();
        assert_eq!(trace.exits.len(), exits);
        assert!(
            (trace.code.entry..trace.code.leave).any(|pc| !trace.live.contains(&pc)),
            "the unreachable skip after the first return is outside the cut",
        );
        trace.code.prepared = script
            .steps
            .read()
            .iter()
            .map(|op| Op::observe(op, &script.publish, true))
            .collect();
        let branch = trace
            .live
            .iter()
            .find_map(|&pc| match trace.code.original[pc] {
                Op::Unless(dest) => Some((pc, dest)),
                _ => None,
            })
            .expect("the conditional edge is observed");
        trace.emit(proof, true);
        if source.contains("if flag: return xs") {
            let (pc, to, from) = trace
                .live
                .iter()
                .find_map(|&pc| match trace.code.original[pc] {
                    Op::ListAlias(to, from) => Some((pc, to, from)),
                    _ => None,
                })
                .expect("a real list snapshot lies in the cut");
            assert!(
                matches!(trace.code.prepared[pc], Op::ListAlias(dst, src) if dst == to && src == from)
            );
            let mut wrong = trace.clone();
            wrong.code.prepared[pc] = Op::ListAlias(to, from + 1);
            wrong.emit(proof, false);
        }
        if source.contains("return [1], ys") {
            let mut altered = trace.clone();
            altered.code = altered_pack(&trace.code, trace.live.iter().copied(), "generic");
            altered.emit(proof, false);
        }
        if source.contains("case xs:") {
            let pc = *trace
                .live
                .iter()
                .find(|&&pc| matches!(trace.code.original[pc], Op::ListLength))
                .expect("a real dynamic list length read lies in the cut");
            assert!(matches!(trace.code.prepared[pc], Op::ListLength));
            let mut replaced = trace.clone();
            replaced.code.prepared[pc] = Op::Advance;
            replaced.emit(proof, false);
        }

        let mut missing = trace.clone();
        missing.live.retain(|&pc| pc != branch.1);
        missing.emit(proof, false);

        let mut wrong_target = trace.clone();
        wrong_target.code.prepared[trace.exits[1]] = Op::Jump(trace.exits[1]);
        wrong_target.emit(proof, false);

        let mut foreign = trace.clone();
        let foreign_exit = foreign.exits.remove(0);
        foreign.code.labels[trace.code.owner].retain(|&pc| pc != foreign_exit);
        foreign.code.labels.push(vec![foreign_exit]);
        foreign.emit(proof, false);

        let mut retargeted = trace.clone();
        retargeted.code.prepared[branch.0] = Op::Unless(if branch.1 == trace.exits[1] {
            branch.0 + 1
        } else {
            trace.exits[1]
        });
        retargeted.emit(proof, false);

        let mut crossing = trace.clone();
        let pc = *trace
            .live
            .iter()
            .find(|&&pc| pc < trace.exits[0] && matches!(trace.code.original[pc], Op::Advance))
            .expect("straight instruction before first leave");
        crossing.code.prepared[pc] = Op::Select(trace.exits[1] - pc);
        crossing.emit(proof, false);
    }
}
