//! Compare incremental splits with the source collector in lean/RunLogic.lean.
use serde::Deserialize;
use std::io::{self, BufRead};
use yu_core::effect::{
    Instr, Mark, Value,
    arm::{Argument, Arms, Rule, Test},
    logic::{Logic, Search, Split},
};
use yu_core::recursive::Definitions;

#[derive(Deserialize)]
struct Sample {
    defs: Definitions,
    code: Instr,
    expected: Expected,
}

#[derive(Deserialize)]
enum Expected {
    Values(Vec<Value>),
    Request(Mark, bool, Vec<(u64, Expected)>),
}

fn check(mut input: Logic<'_, Value>, mut prefix: Vec<Value>, expected: &Expected) {
    loop {
        match (input.msplit(), expected) {
            (Split::End, Expected::Values(values)) => {
                assert_eq!(&prefix, values);
                return;
            }
            (Split::Yield(x, rest), _) => {
                prefix.push(x);
                input = rest;
            }
            (
                Split::Request {
                    mark,
                    payload,
                    resume,
                },
                Expected::Request(key, bit, branches),
            ) => {
                assert_eq!((mark, payload), (key, *bit));
                for (i, subtree) in branches {
                    check(resume(*i), prefix.clone(), subtree);
                }
                return;
            }
            _ => panic!("search diverged from source trace"),
        }
    }
}

fn mark(parent: u64, op: u64) -> Mark {
    Mark {
        parent,
        op,
        weight: vec![0],
    }
}

fn main() {
    let search = Search::new(mark(1, 0), mark(1, 1)).unwrap();
    let mut count = 0;
    for line in io::stdin().lock().lines() {
        let Sample {
            defs,
            code,
            expected,
        } = serde_json::from_str(&line.unwrap()).unwrap();
        let rules = vec![
            Rule {
                mark: mark(2, 0),
                target: 17,
                argument: Argument::Payload,
                test: Test::Boolean,
                yes: 7,
                no: 3,
            },
            Rule {
                mark: mark(2, 1),
                target: 17,
                argument: Argument::Choose(0.into(), (-13).into()),
                test: Test::Zero,
                yes: 9,
                no: 4,
            },
        ];
        let arms = Arms::compile(&defs, rules, |parent| parent == 2).unwrap();
        check(
            search.start(&code, &arms.runner(1024, 8)),
            vec![],
            &expected,
        );
        #[cfg(feature = "jit")]
        check(
            search.start(&code, &arms.jit(1024, 8).unwrap()),
            vec![],
            &expected,
        );
        count += 1;
    }
    assert_eq!(count, 240);
    println!("{count} searches matched Lean");
}
