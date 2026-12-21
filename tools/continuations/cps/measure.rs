//! All implementations consume the same Term. Time complete executions,
//! including result checks and release. Lowering is outside the samples.
use super::{Code, Env, Job, Mode, Op, Stats, Stop, Term, V, Word, evidence::Context, fixtures::*};
use std::{hint::black_box, time::Instant};
use yu_core::effect::bytecode::{Item, Job as VmJob, Program, Pulse, Runtime};

enum Answer {
    Word(Word),
    Pair(Box<(Self, Self)>),
}

impl Answer {
    fn oracle(&self, value: &Item<'_>) {
        match self {
            Self::Word(w) => assert_eq!(value.as_word(), Some(w)),
            Self::Pair(p) => {
                let (x, y) = value.as_pair().unwrap();
                p.0.oracle(x);
                p.1.oracle(y);
            }
        }
    }

    fn candidate(&self, value: &V) {
        match (self, value) {
            (Self::Word(a), V::Leaf(b)) => assert_eq!(a, b),
            (Self::Pair(a), V::Pair(b)) => {
                a.0.candidate(&b.0);
                a.1.candidate(&b.1);
            }
            (_, V::Variant(tag, v)) => panic!("unexpected variant {tag} ({:p})", v),
            _ => panic!("unexpected shape"),
        }
    }
}

fn n(i: i32) -> Answer {
    Answer::Word(int(i))
}
fn pair(x: Answer, y: Answer) -> Answer {
    Answer::Pair(Box::new((x, y)))
}

fn compare(name: &str, term: Term, expected: Answer, count: usize) {
    measure(name, term, expected, count, false)
}

fn measure(name: &str, term: Term, expected: Answer, count: usize, pre_capture: bool) {
    let program = Program::new(term);
    let source = &program.entries()[0];
    // With the outer strict let already evaluated, each timed run
    // receives the same escaped value as its first lexical binding.
    let open = pre_capture.then(|| {
        let Op::LetE(first, body) = *source.cells().last().unwrap() else {
            unreachable!()
        };
        let part = |i| Program::new(Term::new(source.cells()[..=i].to_vec()).unwrap());
        (first, body, part(first), part(body))
    });
    let vm = Runtime::new(&[]);
    let vm_binding = open.as_ref().map(|(_, _, capture, _)| {
        let Pulse::Done(k) = vm.drive(vm.start(capture, vec![]), 100_000) else {
            panic!()
        };
        VmJob::value(k)
    });
    let full = Code::lower(source, false);
    let selective = Code::lower(source, true);
    let cases = [
        ("full", &full, Mode::Scan),
        ("full+ev", &full, Mode::Index),
        ("select", &selective, Mode::Scan),
        ("select+ev", &selective, Mode::Index),
        ("jump", &selective, Mode::JumpScan),
        ("jump+ev", &selective, Mode::JumpIndex),
        ("bulk", &selective, Mode::Bulk),
        ("slices", &selective, Mode::Slices),
        ("adaptive", &selective, Mode::Adaptive),
    ];
    let bindings = cases.map(|(_, code, mode)| {
        open.as_ref().map(|(pc, _, _, _)| {
            let Ok(k @ V::Resume(_)) = code.drive(
                Context::new(code, mode),
                &mut Stats::default(),
                100_000,
                Job::Eval(*pc, Env::default()),
            ) else {
                panic!()
            };
            Job::Ready(k)
        })
    });
    let names = std::iter::once("vm")
        .chain(cases.map(|case| case.0))
        .collect::<Vec<_>>();
    let mut times = vec![[0.0; 3]; names.len()];
    println!(
        "{name} cells={} labels={}/{} columns={}/{} batch={count}",
        source.cells().len(),
        full.joins.len(),
        selective.joins.len(),
        selective.directory.width,
        selective.keys.len()
    );
    for round in 0..=3 {
        for j in 0..names.len() {
            let i = if round % 2 == 0 {
                j
            } else {
                names.len() - 1 - j
            };
            let mut last = Stats::default();
            let start = Instant::now();
            for _ in 0..count {
                if i == 0 {
                    let input = match (&open, &vm_binding) {
                        (Some((_, _, _, body)), Some(k)) => {
                            vm.start(black_box(body), vec![k.clone()])
                        }
                        _ => vm.start(black_box(&program), vec![]),
                    };
                    let Pulse::Done(output) = vm.drive(input, 100_000) else {
                        panic!("VM")
                    };
                    expected.oracle(black_box(&output));
                } else {
                    let mut stats = Stats::default();
                    let (_, code, mode) = cases[i - 1];
                    let code = black_box(code);
                    let result = match (&open, &bindings[i - 1]) {
                        (Some((_, pc, _, _)), Some(k)) => code.drive(
                            Context::new(code, mode),
                            &mut stats,
                            100_000,
                            Job::Eval(*pc, Env::default().bind(k.clone())),
                        ),
                        _ => code.run(mode, &mut stats, 100_000),
                    };
                    match result {
                        Ok(value) => expected.candidate(black_box(&value)),
                        Err(Stop::Request(key, v, weights, k)) => {
                            panic!("unhandled {key:?} {:p} {weights:?} {}", &v, k.len())
                        }
                        Err(_) => panic!("no result"),
                    }
                    last = black_box(stats);
                }
            }
            let ns = start.elapsed().as_secs_f64() * 1e9 / count as f64;
            if round > 0 {
                times[i][round - 1] = ns;
            } else if i > 0 {
                println!("  {} {last:?}", names[i]);
            }
        }
    }
    for (name, mut values) in names.into_iter().zip(times) {
        values.sort_unstable_by(f64::total_cmp);
        let [low, mid, high] = values;
        println!("  {name} {mid:.1} [{low:.1}, {high:.1}] ns");
    }
}

pub fn run() {
    compare("pure", pure(), n(1), 10000);
    compare(
        "escape",
        escape(),
        pair(pair(n(1), n(7)), pair(n(2), n(8))),
        5000,
    );
    measure(
        "reuse",
        escape(),
        pair(pair(n(1), n(7)), pair(n(2), n(8))),
        5000,
        true,
    );
    compare("protected", protected(), pair(n(1), pair(n(5), n(7))), 5000);
    compare(
        "interrupted",
        interrupted(0),
        pair(pair(n(3), n(10)), pair(n(4), n(10))),
        5000,
    );
    compare("deep", deep(256), n(9), 256);
    compare("trim", trim(256), pair(n(1), n(7)), 256);
    compare(
        "mixed",
        interrupted(256),
        pair(pair(n(3), n(10)), pair(n(4), n(10))),
        256,
    );
    compare(
        "retained",
        reenter(B),
        pair(pair(n(1), n(9)), pair(n(2), n(9))),
        5000,
    );
    compare(
        "rebound",
        reenter(A),
        pair(pair(n(1), n(7)), pair(n(2), n(8))),
        5000,
    );
    for (cold, warm, consume) in [
        ("discard", "discard-reuse", false),
        ("consume", "consume-reuse", true),
    ] {
        for (name, pre_capture) in [(cold, false), (warm, true)] {
            let expected = if consume {
                pair(pair(n(1), n(7)), pair(n(2), n(8)))
            } else {
                pair(n(7), n(8))
            };
            measure(name, recapture(256, consume), expected, 256, pre_capture);
        }
    }
}
