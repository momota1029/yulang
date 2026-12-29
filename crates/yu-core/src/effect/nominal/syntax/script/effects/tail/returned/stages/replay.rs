//! Check the argument moves and private window on the emitted calls.
use super::*;
use crate::effect::nominal::syntax::Prelude;
use std::{cell::RefCell, collections::BTreeSet, fmt::Write};

#[derive(PartialEq, Eq, PartialOrd, Ord)]
struct Report {
    producer: usize,
    first: usize,
    stop: usize,
    limit: usize,
    value: usize,
    dest: usize,
    moves: Vec<(usize, usize)>,
}

thread_local! {
    static REPORTS: RefCell<Option<BTreeSet<Report>>> = const { RefCell::new(None) };
}

pub(super) fn observe(stage: &Stage, d: &Driver<'_>, family: usize, call: &Call) {
    let Step::Handler(control) = &d.steps[call.owner] else {
        unreachable!()
    };
    let Control::Procedure(code) = &**control else {
        unreachable!()
    };
    assert!(code.snapshot && code.first == stage.first && code.value == Some(family));
    assert!(
        stage.producer < code.first
            && code.first < stage.stop
            && stage.stop <= family
            && family < code.limit
            && code.limit <= call.dest
    );
    assert_eq!(call.args.first().map(|p| p.0), Some(code.first));
    assert!(call.args.windows(2).all(|p| p[0].0 < p[1].0));
    assert!(call.args.iter().all(|p| p.0 < stage.stop));
    REPORTS.with_borrow_mut(|reports| {
        if let Some(reports) = reports {
            reports.insert(Report {
                producer: stage.producer,
                first: code.first,
                stop: stage.stop,
                limit: code.limit,
                value: family,
                dest: call.dest,
                moves: call.args.clone(),
            });
        }
    });
}

#[test]
fn check_producer_stages() {
    let lib = Prelude::standard().unwrap();
    REPORTS.set(Some(BTreeSet::new()));
    for (param, arg, next, body) in [
        ("x", "4", "y x", "x-y"),
        ("x", "[6,7]", "x y", "x[0]-y"),
        ("x", "{a:6,b:7}", "x y", "x.a-y"),
        ("()", "()", "() y", "y+1"),
    ] {
        let src = format!(
            r"my f (n:int)=
    if n==0: (\{param} -> {{say 71; \y -> {body}}})
    else:
        my lower=f(n-1)
        \{param} -> {{say n; \y -> lower {next}}}
my h=f 3
h {arg} 3"
        );
        lib.compile_script(src.into()).unwrap();
    }
    let reports = REPORTS.take().unwrap();
    assert!(
        reports
            .iter()
            .any(|r| r.moves.iter().any(|(to, src)| to != src))
    );
    assert!(reports.iter().any(|r| r.moves.len() > 2));
    let mut proof =
        String::from("import Yulang.ProducerStages\nopen Yulang.ProducerStages.Replay\n");
    for (
        index,
        Report {
            producer,
            first,
            stop,
            limit,
            value,
            dest,
            mut moves,
        },
    ) in reports.into_iter().enumerate()
    {
        let prefix = format!("example : check {producer} {first} {stop} {limit} {value}");
        writeln!(
            proof,
            "{prefix} {dest} {moves:?} = true := by decide +kernel"
        )
        .unwrap();
        if index == 0 {
            writeln!(
                proof,
                "{prefix} {value} {moves:?} = false := by decide +kernel"
            )
            .unwrap();
            writeln!(proof,"example : check {value} {first} {stop} {limit} {value} {dest} {moves:?} = false := by decide +kernel").unwrap();
            writeln!(proof,"example : check {producer} {first} {first} {limit} {value} {dest} {moves:?} = false := by decide +kernel").unwrap();
            moves.push(moves[0]);
            writeln!(
                proof,
                "{prefix} {dest} {moves:?} = false := by decide +kernel"
            )
            .unwrap();
        }
    }
    if let Ok(path) = std::env::var("YULANG_PRODUCER_STAGES") {
        std::fs::write(path, proof).unwrap();
    }
}
