//! Time two complete images in the same process. The instrumented image
//! writes two-byte phase markers directly to this sink, never to a file.
use std::io::{self, Write};
use std::time::{Duration, Instant};
use yu_core::effect::nominal::syntax::{Prelude, script::Host};

#[derive(Clone, Default)]
struct Phase {
    elapsed: Duration,
    visits: usize,
}

struct Trace {
    output: Vec<u8>,
    phases: Vec<Phase>,
    current: usize,
    last: Instant,
}

impl Trace {
    fn advance(&mut self, now: Instant) {
        self.phases[self.current].elapsed += now - self.last;
        self.last = now;
    }
}

impl Write for Trace {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        // Host::write forwards a complete out::write string. Any change
        // to that convention also trips the output and visit checks.
        if let [b'@', code @ b'A'..=b'Z'] = bytes {
            self.advance(Instant::now());
            self.current = (code - b'A') as usize;
            self.phases[self.current].visits += 1;
        } else {
            self.output.extend_from_slice(bytes);
        }
        Ok(bytes.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

fn main() {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let [source, count, repeats, compare, paths @ ..] = &args[..] else {
        panic!("expected instrumented script, phase count, repeats, compare and input pairs");
    };
    assert!(!paths.is_empty() && paths.len() % 2 == 0);
    let compare = compare.parse::<bool>().unwrap();
    let count: usize = count.parse().unwrap();
    let prelude = Prelude::standard().unwrap();
    let entry = Some(std::path::Path::new("examples/22_variable_fit.yu"));
    let original = prelude
        .compile_at(
            include_str!("../../examples/22_variable_fit.yu").into(),
            entry,
            false,
        )
        .unwrap();
    let marked = prelude
        .compile_at(
            std::fs::read_to_string(source).unwrap().into(),
            entry,
            false,
        )
        .unwrap();
    for (dataset, paths) in paths.chunks_exact(2).enumerate() {
        // Compare the complete output across storage modes and instrumentation.
        let mut reference = None;
        for sample in 0..=repeats.parse::<usize>().unwrap() {
            for reread in [sample % 2 == 1, sample % 2 == 0] {
                if reread && !compare {
                    continue;
                }
                let mut args = paths.to_vec();
                if reread {
                    args.push("--reread".into());
                }
                let storage = if reread { "reread" } else { "cache" };
                for profile in [sample % 2 == 1, sample % 2 == 0] {
                    let mut trace = Trace {
                        output: Vec::new(),
                        phases: vec![Phase::default(); count],
                        current: 0,
                        last: Instant::now(),
                    };
                    let start = Instant::now();
                    if profile {
                        trace.last = start;
                        marked
                            .run_with_args(&mut trace, 1000, Host::Native, &args)
                            .unwrap();
                    } else {
                        original
                            .run_with_args(&mut trace.output, 1000, Host::Native, &args)
                            .unwrap();
                    }
                    let end = Instant::now();
                    trace.advance(end);
                    assert_eq!(
                        reference.get_or_insert_with(|| trace.output.clone()),
                        &trace.output
                    );
                    let mode = if profile { "marked" } else { "original" };
                    if sample == 0 && !reread && dataset == 0 {
                        std::fs::write(
                            std::path::Path::new(source).with_file_name(format!("{mode}.out")),
                            &trace.output,
                        )
                        .unwrap();
                    }
                    print!(
                        "{dataset} {storage} {sample} {mode} {}",
                        (end - start).as_nanos()
                    );
                    if profile {
                        for phase in trace.phases {
                            print!(" {} {}", phase.elapsed.as_nanos(), phase.visits);
                        }
                    }
                    println!();
                }
            }
        }
    }
}
