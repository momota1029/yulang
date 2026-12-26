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
                #[cfg(not(prepared_columns))]
                {
                    let start = Instant::now();
                    for _ in 0..count {
                        let mut out = Vec::new();
                        program.run_with_args(&mut out, 65_536, Host::Native, &[])?;
                        assert_eq!(out, expected);
                    }
                    println!("{}", start.elapsed().as_nanos());
                }
                #[cfg(prepared_columns)]
                {
                    assert_eq!(count, 1);
                    let mut out = Interval::default();
                    program.run_with_args(&mut out, 65_536, Host::Native, &[])?;
                    assert_eq!(out.bytes, expected);
                    println!("{}", out.duration.unwrap().as_nanos());
                }
            }
            // A binary built without the optional backend would also
            // produce the right numbers. Check the observed path in a
            // separate VM after the last timed sample.
            #[cfg(any(verify_native, column_counts, list_counts))]
            {
                let (bytes, report) = program.observe(65_536).unwrap();
                assert_eq!(bytes, expected);
                #[cfg(list_counts)]
                eprintln!(
                    "{} {} copied_items={} in_place={} closures={}",
                    path.file_name().unwrap().to_string_lossy(),
                    args.next().unwrap().to_string_lossy(),
                    report.copied_items,
                    report.in_place,
                    report.closures,
                );
                #[cfg(verify_native)]
                assert!(
                    report.native_steps > 0 && report.native_steps <= report.grouped_steps,
                    "no native execution for {} (check --jit and its target)",
                    path.display()
                );
                #[cfg(column_counts)]
                {
                    assert!(
                        report.native_steps + report.certified_steps + report.streamed_steps
                            <= report.grouped_steps
                    );
                    assert!(report.rounded_steps <= report.streamed_steps);
                    eprintln!(
                        "{} {} grouped={} certified={} native={} streamed={} rounded={}",
                        path.file_name().unwrap().to_string_lossy(),
                        if cfg!(verify_native) {
                            "jit"
                        } else {
                            "candidate"
                        },
                        report.grouped_steps,
                        report.certified_steps,
                        report.native_steps,
                        report.streamed_steps,
                        report.rounded_steps,
                    );
                }
                #[cfg(all(verify_native, not(column_counts)))]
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

// say writes synchronously to the host. Mark the interval around the
// calculation, then check all three lines, including the answer.
#[cfg(prepared_columns)]
#[derive(Default)]
struct Interval {
    bytes: Vec<u8>,
    start: Option<Instant>,
    duration: Option<std::time::Duration>,
}

#[cfg(prepared_columns)]
impl io::Write for Interval {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        if let Some(start) = self.start
            && self.duration.is_none()
        {
            self.duration = Some(start.elapsed());
            assert_eq!(bytes, b"1\n");
        }
        self.bytes.extend_from_slice(bytes);
        if self.start.is_none() {
            assert_eq!(bytes, b"0\n");
            self.start = Some(Instant::now());
        }
        Ok(bytes.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}
