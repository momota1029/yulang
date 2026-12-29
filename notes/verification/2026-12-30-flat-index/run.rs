//! Invoke the checked program repeatedly without the CLI register backend.
use std::{env, fs, hint::black_box, time::Instant};
use yu_core::effect::nominal::syntax::Prelude;

fn main() {
    let mut args = env::args().skip(1);
    let rounds: usize = args.next().unwrap().parse().unwrap();
    let library = Prelude::standard().unwrap();
    for path in args {
        let src = fs::read_to_string(&path).unwrap();
        let program = library
            .compile_script(src.into())
            .unwrap_or_else(|e| panic!("{path} {e:?}"));
        let mut text = Vec::new();
        for trial in 0..=rounds {
            text.clear();
            let start = Instant::now();
            let value = black_box(&program).run(&mut text, 128);
            let ns = start.elapsed().as_nanos();
            println!(
                "{}\t{}\t{}\t{}\t{:?}\t{:?}",
                path.rsplit('/').next().unwrap(),
                trial,
                ns,
                program.control_words(),
                value,
                String::from_utf8(text.clone()).unwrap()
            );
        }
    }
}
