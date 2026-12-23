//! Time the same pipeline as a native, non-rendering Yulang file.
use std::io::{self, BufRead};
use std::path::PathBuf;
use std::sync::Arc;
use std::time::Instant;
use yu_core::effect::nominal::syntax::script::{Host, RunInput, RunTarget};

#[path = "../../crates/yu-core/native/allocator.rs"]
mod allocator;

fn main() {
    let mut args = std::env::args_os().skip(1);
    let path = PathBuf::from(args.next().unwrap());
    let source: Arc<str> = std::fs::read_to_string(&path).unwrap().into();
    let expected = std::fs::read(args.next().unwrap()).unwrap();
    assert_eq!(std::env::var("YULANG_CACHE").unwrap(), "off");
    println!("ready");
    for line in io::stdin().lock().lines() {
        let id = line.unwrap();
        let mut out = Vec::new();
        let mut times = None;
        let start = Instant::now();
        let request = RunInput::standard(&source, Some(&path), true, true).unwrap();
        let prepared = Instant::now();
        let _roots = request
            .execute(|target| {
                let checked = Instant::now();
                let (engine, roots) = match target {
                    RunTarget::Registers(program) => {
                        program.run_with_args(&mut out, 65_536, Host::Native, &[])?;
                        ("registers", Vec::new())
                    }
                    RunTarget::Script(script, None) => (
                        "script",
                        script.run_with_args(&mut out, 65_536, Host::Native, &[])?,
                    ),
                    RunTarget::Script(_, Some(_)) => panic!("rendering is not supported"),
                };
                times = Some((engine, checked, Instant::now()));
                Ok(roots)
            })
            .unwrap();
        let done = Instant::now();
        if out != expected {
            let at = out
                .iter()
                .zip(&expected)
                .take_while(|(a, b)| a == b)
                .count();
            panic!("{}: stdout differs at byte {at}", path.display());
        }
        let (engine, checked, ran) = times.unwrap();
        let stamps = [start, prepared, checked, ran, done];
        print!("{id} {engine}");
        for pair in stamps.windows(2) {
            print!(" {}", (pair[1] - pair[0]).as_nanos());
        }
        println!(" {}", (done - start).as_nanos());
    }
}
