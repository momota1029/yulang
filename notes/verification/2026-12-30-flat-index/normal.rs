//! Run the same aggregate with the CLI execution target.
use std::{env, fs, hint::black_box, path::PathBuf, sync::Arc, time::Instant};
use yu_core::effect::nominal::syntax::script::{RunInput, RunTarget};

fn main() {
    let mut args = env::args_os().skip(1);
    let rounds: usize = args.next().unwrap().to_str().unwrap().parse().unwrap();
    let path = PathBuf::from(args.next().unwrap());
    let src: Arc<str> = fs::read_to_string(&path).unwrap().into();
    let now = Instant::now();
    RunInput::standard(&src, Some(&path), true, true)
        .unwrap()
        .execute(|target| {
            let RunTarget::Registers(p) = target else {
                panic!("not running the register target")
            };
            eprintln!("prepare_ns {}", now.elapsed().as_nanos());
            for trial in 0..=rounds {
                let start = Instant::now();
                let out = black_box(p).run(65536).unwrap();
                let ns = start.elapsed().as_nanos();
                assert_eq!(out, b"37773312\n");
                println!("{trial}\t{ns}\t37773312");
            }
            Ok(Vec::new())
        })
        .unwrap();
}
