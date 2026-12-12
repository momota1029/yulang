//! cargo run --locked --release -p yu-core --features jit --example time_logic
//! Report preparation separately. Alternate warm paths, verify every answer.
use std::hint::black_box;
use std::time::{Duration, Instant};
use yu_core::effect::{
    Instr, Mark, Value,
    arm::{Argument, Arms, Rule, Test},
    logic::{Logic, Search, Split},
};
use yu_core::interval::Term;
use yu_core::recursive::{Action, Arg, Body, Definition, Definitions, Parameter};

const PICKS: usize = 13;
const ROUNDS: usize = 9;

fn mark(op: u64) -> Mark {
    Mark {
        parent: 1,
        op,
        weight: vec![0],
    }
}

fn measure(mut xs: Logic<'_, Value>) -> Duration {
    let start = Instant::now();
    for _ in 0..(1 << PICKS) {
        let Split::Yield(Value::Int(7), tail) = black_box(xs.msplit()) else {
            panic!("incorrect answer")
        };
        xs = tail;
    }
    assert!(matches!(xs.msplit(), Split::End));
    start.elapsed()
}

fn main() {
    let search = Search::new(mark(0), mark(1)).unwrap();
    let code = (0..PICKS).fold(Instr::Send(mark(2), true), |rest, _| {
        Instr::Seq(Box::new(Instr::Send(mark(0), false)), Box::new(rest))
    });
    let defs = Definitions {
        names: vec![7],
        captured: vec![],
        declarations: [(
            7,
            Definition {
                param: Parameter::Plain(Term::Hole(8)),
                body: Body::IfZero(Action::Ret(Arg::Input), Action::Call(7, Arg::Dec)),
                extra: vec![],
            },
        )]
        .into(),
    };
    println!(
        "{} answers per run, median of {ROUNDS} warm runs",
        1 << PICKS
    );
    for n in [0usize, 16, 1024] {
        let rule = Rule {
            mark: mark(2),
            target: 7,
            argument: Argument::Choose(n.into(), 0.into()),
            test: Test::Zero,
            yes: 7,
            no: 9,
        };
        let start = Instant::now();
        let arms = Arms::compile(&defs, vec![rule], |_| true).unwrap();
        let linked = arms.runner(512, n + 1);
        let prepare = start.elapsed();
        let start = Instant::now();
        let native = arms.jit(512, n + 1).unwrap();
        let compile = start.elapsed();
        let engines = [&linked, &native];
        let mut samples = [Vec::with_capacity(ROUNDS), Vec::with_capacity(ROUNDS)];
        for engine in engines {
            measure(search.start(&code, engine));
        }
        for i in 0..ROUNDS {
            for e in [i % 2, 1 - i % 2] {
                samples[e].push(measure(search.start(&code, engines[e])));
            }
        }
        let [vm, jit] = samples.map(|mut times| {
            times.sort_unstable();
            times[ROUNDS / 2]
        });
        println!(
            "{n:4} decrements per answer, infer + link {prepare:?}, JIT build {compile:?}, VM {vm:?}, JIT {jit:?}"
        );
    }
}
