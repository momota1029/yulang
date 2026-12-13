//! Compare independent closed enum calls, including the terminal outcome,
//! with the checked scalar specialization in lean/RunCases.lean.
use serde::Deserialize;
use std::io::{self, BufRead};
use yu_core::{
    effect::nominal::syntax::{Cause, Prelude},
    fatal::Exit,
    interval::{Problem, Term},
    mono::{Image, Outcome, Value},
};

#[derive(Deserialize)]
struct Case {
    source: String,
    target: Term,
    expected: Option<Expected>,
}

#[derive(Deserialize)]
#[serde(untagged)]
enum Expected {
    Abort {
        abort: String,
    },
    Return {
        image: Image,
        input: Value,
        value: Value,
    },
}

fn main() {
    assert_eq!(std::env::args().nth(1).as_deref(), Some("--check"));
    let prelude = Prelude::standard().unwrap();
    let mut counts = [0usize; 3];
    for (i, line) in io::stdin().lock().lines().enumerate() {
        let case: Case = serde_json::from_str(&line.unwrap()).unwrap();
        let result = prelude
            .compile_cases(case.source.into(), [case.target], Problem::default())
            .map(|mut b| b.entries.pop().unwrap());
        match (result, case.expected) {
            (
                Ok(Exit::Return(e)),
                Some(Expected::Return {
                    image,
                    input,
                    value,
                }),
            ) => {
                assert_eq!(e.input, input, "input {i}");
                assert_eq!(e.image, image, "image {i}");
                let program = e.image.link().unwrap();
                #[cfg(feature = "jit")]
                let actual = program.jit().unwrap().run(0, e.input, 1);
                #[cfg(not(feature = "jit"))]
                let actual = program.run(0, e.input, 1);
                assert_eq!(actual, Outcome::Ok(value), "result {i}");
                counts[0] += 1;
            }
            (Ok(Exit::Abort(msg)), Some(Expected::Abort { abort })) => {
                assert_eq!(&*msg, abort, "abort {i}");
                counts[1] += 1;
            }
            (Err(e), None) if e.cause == Cause::InconsistentTypes => counts[2] += 1,
            (Err(e), _) => panic!("unexpected diagnostic {e:?} at {i}"),
            _ => panic!("unexpected outcome at {i}"),
        }
    }
    assert!(counts.iter().all(|n| *n > 0));
    println!(
        "enum functions: {} images and results, {} aborts, {} rejections matched Lean",
        counts[0], counts[1], counts[2]
    );
}
