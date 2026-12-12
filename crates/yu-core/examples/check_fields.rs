//! Compare normalized open rows and field applications with Lean.
use serde::Deserialize;
use std::io::{self, BufRead};
use yu_core::{
    effect::{
        Value,
        field::{
            Arrow, Bound, Field, Return, Transfer,
            callbacks::{Batch, Body},
        },
        infer::Row,
    },
    interval::{Base, Problem, Term},
    mono,
};

#[derive(Deserialize)]
enum Case {
    Rows(Box<Rows>),
    Callbacks(Callbacks),
}

#[derive(Deserialize)]
struct Callbacks {
    input: Base,
    output: Base,
    sample: Value,
    bodies: Vec<Body>,
    expected: Option<Vec<Value>>,
}

fn scalar(x: &Value) -> mono::Value {
    match x {
        Value::Int(n) => mono::Value::Num((*n).into()),
        Value::Bit(b) => mono::Value::Bit(*b),
        Value::Tag(..) => panic!("expected scalar"),
    }
}

fn callbacks(case: Callbacks, i: usize) -> bool {
    let mut batch = Batch::new(Problem::default());
    for body in case.bodies {
        batch
            .push(0, body, || {
                Ok::<_, ()>(Field {
                    expected: Arrow {
                        input: Term::Atom(case.input),
                        output: Term::Atom(case.output),
                    },
                    result: Return::Unit,
                    effects: Transfer::new(Bound::default(), Bound::default()),
                })
            })
            .unwrap();
    }
    match (batch.solve(), case.expected) {
        (None, None) => false,
        (Some(calls), Some(expected)) => {
            let image = calls.image().unwrap();
            assert_eq!(image.entries.len(), expected.len());
            let program = image.link().unwrap();
            for (j, v) in expected.iter().enumerate() {
                assert_eq!(
                    program.run(j, scalar(&case.sample), 1),
                    mono::Outcome::Ok(scalar(v)),
                    "callback {i}, entry {j}"
                );
            }
            true
        }
        _ => panic!("callback acceptance {i}"),
    }
}

#[derive(Deserialize)]
struct Rows {
    accepts: Bound,
    emits: Bound,
    actual: Row,
    rigid: bool,
    projected: Option<Row>,
}

fn main() {
    let mut counts = [0usize; 6];
    for (i, line) in io::stdin().lock().lines().enumerate() {
        let case = match serde_json::from_str(&line.unwrap()).unwrap() {
            Case::Rows(r) => *r,
            Case::Callbacks(c) => {
                counts[4 + usize::from(callbacks(c, i))] += 1;
                continue;
            }
        };
        let t = Transfer::new(case.accepts, case.emits);
        let mut body = Bound::default();
        body.include(t.callback());
        body.mask(&case.actual);
        assert_eq!(t.result().admits(&body), case.rigid, "construction {i}");
        assert_eq!(t.project(case.actual), case.projected, "projection {i}");
        counts[usize::from(case.rigid)] += 1;
        counts[2 + usize::from(case.projected.is_some())] += 1;
    }
    println!(
        "field callbacks: {} accepted, {} rejected",
        counts[5], counts[4]
    );
    assert!(counts.iter().all(|&n| n > 0));
    println!(
        "field rows: {} constructions, {} projections checked",
        counts[0] + counts[1],
        counts[2] + counts[3]
    );
}
