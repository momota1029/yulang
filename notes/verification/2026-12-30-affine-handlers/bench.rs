//! Use the previous paired runner's protocol. Verify counters outside the timer.
use std::{env, fs, path::PathBuf, time::Instant};
use yu_core::effect::nominal::syntax::Prelude;

fn main() {
    let lib = Prelude::standard().unwrap();
    let mut args = env::args_os().skip(1).peekable();
    let checking = args.next_if(|a| a == "--check").is_some();
    for path in args.map(PathBuf::from) {
        let src = fs::read_to_string(&path).unwrap();
        let expected = fs::read(path.with_extension("out")).unwrap();
        let name = path.file_stem().unwrap().to_str().unwrap();
        let start = Instant::now();
        let p = lib.compile_cps_program_at(src.into(), None).unwrap();
        let elapsed = start.elapsed().as_nanos();
        if !checking {
            println!("{elapsed}");
            for _ in 0..6 {
                let start = Instant::now();
                let bytes = p.run(65536).unwrap();
                let ns = start.elapsed().as_nanos();
                assert_eq!(bytes, expected, "{name}");
                println!("{ns} {}", std::str::from_utf8(&bytes).unwrap().trim());
            }
        }
        let (bytes, stats) = p.evaluate_ssa(65536).unwrap();
        assert_eq!(bytes, expected, "{name}");
        #[cfg(trial)]
        let stops = stats.ssa_stops;
        #[cfg(not(trial))]
        let stops = 0;
        if checking {
            println!(
                "{name}\t{}\t{}\t{stops}\t{}\t{}",
                stats.ssa_steps, stats.ssa_requests, stats.ssa_native_steps, stats.ssa_rollbacks,
            );
        } else {
            println!(
                "{} {} {} {}",
                stats.ssa_steps, stats.ssa_requests, stats.ssa_native_steps, stats.ssa_rollbacks,
            );
        }
    }
}
