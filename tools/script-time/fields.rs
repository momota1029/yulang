//! Run one file workload per sample. The caller supplies script, input,
//! expected output and arity. No compilation or fixture setup is timed.
use std::fs;
use std::io::{self, BufRead, Write};
use std::time::Instant;
use yu_core::effect::nominal::syntax::{Prelude, script::Host};

fn main() {
    let lib = Prelude::standard().unwrap();
    let args: Vec<_> = std::env::args().skip(1).collect();
    assert_eq!(args.len() % 4, 0);
    let cases: Vec<_> = args
        .chunks_exact(4)
        .map(|case| {
            let source = fs::read_to_string(&case[0]).unwrap();
            let image = lib.compile_script(source.into()).unwrap();
            let paths = vec![case[1].clone(); case[3].parse().unwrap()];
            (image, paths, fs::read(&case[2]).unwrap())
        })
        .collect();

    let mut stdout = io::stdout().lock();
    writeln!(stdout, "ready").unwrap();
    stdout.flush().unwrap();
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let (index, count) = line.split_once(' ').unwrap();
        assert_eq!(count, "1");
        let (image, paths, expected) = &cases[index.parse::<usize>().unwrap()];
        let mut out = Vec::new();
        let start = Instant::now();
        image
            .run_with_args(&mut out, 1000, Host::Native, paths)
            .unwrap();
        let ns = start.elapsed().as_nanos();
        assert_eq!(out, *expected, "case {index}");
        writeln!(stdout, "{ns}").unwrap();
        stdout.flush().unwrap();
    }
}
