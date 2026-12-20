//! Compile once and time a complete fit, including reading each file.
//! The caller compares both workers' output after all paired samples.
use std::io::{self, BufRead, Write};
use std::time::Instant;
use yu_core::effect::nominal::syntax::{Prelude, script::Host};

fn main() {
    let mut args: Vec<_> = std::env::args().skip(1).collect();
    let file = match args.len() {
        2 => "examples/22_variable_fit.yu".to_owned(),
        3 => args.pop().unwrap(),
        _ => panic!("expected train and test paths, optionally followed by a script"),
    };
    let source = std::fs::read_to_string(&file).unwrap();
    let image = Prelude::standard()
        .unwrap()
        .compile_at(source.into(), Some(std::path::Path::new(&file)), false)
        .unwrap();
    let mut stdout = io::stdout().lock();
    writeln!(stdout, "ready").unwrap();
    stdout.flush().unwrap();
    let mut expected = None;
    for line in io::stdin().lock().lines() {
        assert_eq!(line.unwrap(), "0 1");
        let mut out = Vec::new();
        let start = Instant::now();
        image
            .run_with_args(&mut out, 1000, Host::Native, &args)
            .unwrap();
        let ns = start.elapsed().as_nanos();
        assert_eq!(&out, expected.get_or_insert_with(|| out.clone()));
        writeln!(stdout, "{ns}").unwrap();
        stdout.flush().unwrap();
    }
    let path = std::env::current_exe().unwrap().with_extension("out");
    std::fs::write(path, expected.unwrap()).unwrap();
}
