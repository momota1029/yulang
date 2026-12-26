//! One precompiled script run is the unit of work. Only batch execution
//! and result verification lie between the two clock reads.
use std::hint::black_box;
use std::io::{self, BufRead, Write};
use std::time::Instant;
use yu_core::effect::nominal::syntax::Prelude;

fn main() {
    let lib = Prelude::standard().unwrap();
    let mut args = std::env::args().skip(1);
    let (expected, before, after);
    let mode = args.next();
    let cases: &[(&str, &str)] = if mode.as_deref() == Some("--pair") {
        // Compare two Yulang implementations in the same process. Both
        // must return the same single root and write nothing to stdout.
        expected = args.next().unwrap();
        before = std::fs::read_to_string(args.next().unwrap()).unwrap();
        after = std::fs::read_to_string(args.next().unwrap()).unwrap();
        assert!(args.next().is_none());
        &[(&before, &expected), (&after, &expected)]
    } else if mode.as_deref() == Some("--dense") {
        &[(include_str!("dense.yu"), "269074132440.0")]
    } else {
        &[
            (include_str!("parity.yu"), "true"),
            (include_str!("poly.yu"), "true"),
            (include_str!("sum.yu"), "8400"),
            (include_str!("mix.yu"), "34946"),
        ]
    };
    let scripts: Vec<_> = cases
        .iter()
        .map(|&(source, expected)| (lib.compile_script(source.into()).unwrap(), expected))
        .collect();
    let mut stdout = io::stdout().lock();
    writeln!(stdout, "ready").unwrap();
    stdout.flush().unwrap();
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let (case, count) = line.split_once(' ').unwrap();
        let (program, expected) = &scripts[case.parse::<usize>().unwrap()];
        let count = count.parse::<usize>().unwrap();
        let mut out = Vec::new();
        let start = Instant::now();
        for _ in 0..count {
            let mut roots = program.run(&mut out, 65536).unwrap();
            assert_eq!(roots.len(), 1);
            let result = black_box(roots.pop().unwrap());
            assert_eq!(&result, expected);
        }
        let ns = start.elapsed().as_nanos();
        assert!(out.is_empty());
        writeln!(stdout, "{ns}").unwrap();
        stdout.flush().unwrap();
    }
}
