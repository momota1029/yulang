//! Compare acceptance, the full output type and row, and every sampled
//! reply after suspending any of the application stages.
use serde::Deserialize;
use std::io::{self, BufRead};
use yu_core::effect::{
    Mark, Value,
    call::{Call, ResultStep},
    infer::Summary,
};

#[derive(Deserialize)]
struct Case {
    input: Call,
    expected: Option<Expected>,
}
#[derive(Deserialize)]
struct Expected {
    summary: Summary,
    trace: Trace,
}
#[derive(Deserialize)]
enum Trace {
    Return(Value),
    Request(Mark, bool, Vec<(u64, Trace)>),
}

fn compare(actual: ResultStep<'_>, expected: Trace) -> usize {
    match (actual, expected) {
        (ResultStep::Returned(x), Trace::Return(y)) => {
            assert_eq!(x, y);
            0
        }
        (ResultStep::Suspended(q), Trace::Request(o, x, branches)) => {
            assert_eq!((q.mark(), q.payload()), (&o, x));
            branches
                .into_iter()
                .map(|(i, t)| 1 + compare(q.resume(i, 256), t))
                .sum()
        }
        _ => panic!("wrong result or suspension"),
    }
}

fn main() {
    let mut counts = [0usize; 3];
    for (i, line) in io::stdin().lock().lines().enumerate() {
        let Case { input, expected } = serde_json::from_str(&line.unwrap()).unwrap();
        // All nested Install nodes in RunCalls use glob. The outer
        // factory permissions, including denials, are part of the input.
        match (input.compile(&|_, _| true), expected) {
            (Err(_), None) => counts[1] += 1,
            (Ok(p), Some(e)) => {
                counts[0] += 1;
                assert_eq!(p.summary(), &e.summary, "summary on line {}", i + 1);
                counts[2] += compare(p.run(256), e.trace);
            }
            (Err(err), Some(_)) => panic!("unexpected {err:?} on line {}", i + 1),
            (Ok(_), None) => panic!("unexpected acceptance on line {}", i + 1),
        }
    }
    assert!(counts.iter().all(|n| *n > 0));
    let [accepted, rejected, resumes] = counts;
    println!(
        "{accepted} accepted calls, {rejected} rejected calls, {resumes} resumes matched Lean"
    );
}
