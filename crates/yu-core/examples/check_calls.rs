//! Check calls and nominal cases against both Lean evaluation paths.
use serde::{Deserialize, de::DeserializeOwned};
use std::io::{self, BufRead};
use yu_core::effect::{Interaction, Mark, Value, call, infer::Summary, nominal};

#[derive(Deserialize)]
struct Case<T> {
    input: T,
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

fn compare<P>(
    actual: Interaction<P>,
    expected: Trace,
    request: &impl Fn(&P, &Mark, bool),
    resume: &impl Fn(&P, u64, usize) -> Interaction<P>,
) -> usize {
    match (actual, expected) {
        (Interaction::Returned(x), Trace::Return(y)) => {
            assert_eq!(x, y);
            0
        }
        (Interaction::Suspended(q), Trace::Request(o, x, branches)) => {
            request(&q, &o, x);
            branches
                .into_iter()
                .map(|(i, t)| 1 + compare(resume(&q, i, 256), t, request, resume))
                .sum()
        }
        _ => panic!("wrong result or suspension"),
    }
}

fn check<T: DeserializeOwned, P, E: std::fmt::Debug>(
    name: &str,
    compile: impl Fn(T) -> Result<P, E>,
    run: impl Fn(P, Expected, usize) -> usize,
) {
    let mut counts = [0usize; 3];
    for (i, line) in io::stdin().lock().lines().enumerate() {
        let Case { input, expected } = serde_json::from_str(&line.unwrap()).unwrap();
        match (compile(input), expected) {
            (Err(_), None) => counts[1] += 1,
            (Ok(p), Some(e)) => {
                counts[0] += 1;
                counts[2] += run(p, e, i + 1);
            }
            (Err(err), Some(_)) => panic!("unexpected {err:?} on line {}", i + 1),
            (Ok(_), None) => panic!("unexpected acceptance on line {}", i + 1),
        }
    }
    assert!(counts.iter().all(|n| *n > 0));
    let [accepted, rejected, resumes] = counts;
    println!(
        "{accepted} accepted {name}, {rejected} rejected {name}, {resumes} resumes matched Lean"
    );
}

fn main() {
    // The fixtures use glob on inner Install nodes. Outer permissions
    // (including denials) are explicit in the input.
    match std::env::args().nth(1).as_deref() {
        None => check(
            "calls",
            |x: call::Call| x.compile(&|_, _| true),
            |p, e, line| {
                assert_eq!(p.summary(), &e.summary, "summary on line {line}");
                compare(
                    p.run(256),
                    e.trace,
                    &|q, o, x| assert_eq!((q.mark(), q.payload()), (o, x)),
                    &call::Pause::resume,
                )
            },
        ),
        Some("nominal") => check(
            "enum cases",
            |x: nominal::Source| x.compile(&|_, _| true),
            |p, e, line| {
                assert_eq!(p.summary(), &e.summary, "summary on line {line}");
                compare(
                    p.run(256),
                    e.trace,
                    &|q, o, x| assert_eq!((q.mark(), q.payload()), (o, x)),
                    &nominal::Pause::resume,
                )
            },
        ),
        Some(other) => panic!("unknown suite {other}"),
    }
}
