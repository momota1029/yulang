//! Isolate the loaded instruction machine. Compile once per case, time
//! start, drive, result inspection and release together. All calls check
//! their result and the number of logical instruction reads.
use std::{hint::black_box, time::Instant};
use yu_core::{
    effect::bytecode::{Op::*, Program, Pulse, Runtime, Term, Word},
    recursive::branch::Value,
};

const N: usize = 4096;

fn bench(name: &str, runs: usize, mut f: impl FnMut() -> u128) {
    let cost = f();
    let mut samples = [0; 11];
    for time in &mut samples {
        let t = Instant::now();
        for _ in 0..runs {
            assert_eq!(black_box(f()), cost);
        }
        *time = t.elapsed().as_nanos() / runs as u128;
    }
    samples.sort_unstable();
    println!(
        "{name}\t{cost}\t{}\t{}\t{}",
        samples[5], samples[2], samples[8]
    );
}

fn main() {
    let unit = || Lit(Word::Unit);
    let yes = || Lit(Word::Scalar(Value::Bit(true)));
    let code = |v| Program::new(Term::new(v).unwrap());
    let mut branches = vec![unit(), yes()];
    for i in 0..N {
        branches.push(Branch(1, if i == 0 { 0 } else { i + 1 }, 0));
    }
    let tree = code(branches);
    let tags = code(
        std::iter::once(unit())
            .chain((0..N).map(|i| Variant(i, i)))
            .collect(),
    );
    let key = (1, 0);
    let many = code(vec![
        unit(),
        Request(key, 0),
        Var(0),
        Var(1),
        yes(),
        App(3, 4),
        App(3, 0),
        Pair(5, 6),
        Handler(key, 1, 2, 7),
    ]);
    let library = [code(vec![Var(1), Var(0), App(0, 1)])];
    let loop_call = code(vec![Var(0), unit(), App(0, 1)]);
    let vm = Runtime::new(&[]);
    let recur = Runtime::new(&library);
    println!("case\treads\tmedian_ns\tp25_ns\tp75_ns");
    bench("branches", 20, || {
        let (p, reads) = vm.drive_counted(vm.start(black_box(&tree), vec![]), 4 * N);
        let Pulse::Done(v) = p else {
            panic!("missing branch result")
        };
        assert_eq!(v.as_word(), Some(&Word::Unit));
        reads
    });
    bench("variants", 12, || {
        let (p, reads) = vm.drive_counted(vm.start(black_box(&tags), vec![]), 4 * N);
        let Pulse::Done(v) = p else {
            panic!("missing variant result")
        };
        assert_eq!(v.as_variant().unwrap().0, N - 1);
        reads
    });
    bench("resume_twice", 4096, || {
        let (p, reads) = vm.drive_counted(vm.start(black_box(&many), vec![]), 40);
        let Pulse::Done(v) = p else {
            panic!("missing pair")
        };
        let (l, r) = v.as_pair().unwrap();
        assert_eq!(l.as_word(), Some(&Word::Scalar(Value::Bit(true))));
        assert_eq!(r.as_word(), Some(&Word::Unit));
        reads
    });
    bench("global_prefix", 12, || {
        let (p, reads) = recur.drive_counted(recur.start(black_box(&loop_call), vec![]), 4 * N);
        assert!(matches!(p, Pulse::Step(_)));
        assert_eq!(reads, 4 * N as u128 + 1);
        reads
    });
}
