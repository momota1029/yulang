//! Isolate the cost of entering a checked program with a fresh machine.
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
    RunInput::standard(&source, Some(&path), true, true)
        .unwrap()
        .execute(|target| {
            let RunTarget::Registers(program) = target else {
                panic!("input did not select the register machine");
            };
            println!("ready");
            for line in io::stdin().lock().lines() {
                let line = line.unwrap();
                let count: usize = line.strip_prefix("0 ").unwrap().parse().unwrap();
                assert!(count > 0);
                let start = Instant::now();
                for _ in 0..count {
                    let mut out = Vec::new();
                    program.run_with_args(&mut out, 65_536, Host::Native, &[])?;
                    assert_eq!(out, expected);
                }
                println!("{}", start.elapsed().as_nanos());
            }
            // A binary built without the optional backend would also
            // produce the right numbers. Check the observed path in a
            // separate VM after the last timed sample.
            #[cfg(verify_native)]
            {
                let (bytes, report) = program.observe(65_536).unwrap();
                assert_eq!(bytes, expected);
                assert!(
                    report.native_steps > 0 && report.native_steps <= report.grouped_steps,
                    "no native execution for {} (check --jit and its target)",
                    path.display()
                );
                eprintln!(
                    "{} observed {} native steps of {} grouped",
                    path.file_name().unwrap().to_string_lossy(),
                    report.native_steps,
                    report.grouped_steps
                );
            }
            Ok(Vec::new())
        })
        .unwrap();
}
