//! Linux. One fresh register program and thread-local JIT cache per request.
//! Thread creation, compilation and teardown are outside the measured interval.
use std::{
    fs,
    io::{self, BufRead, Write},
    path::PathBuf,
    thread,
    time::Instant,
};
use yu_core::effect::nominal::syntax::{Prelude, script::Host};

#[path = "../../../crates/yu-core/native/allocator.rs"]
mod allocator;

fn main() {
    assert_eq!(std::env::var("YUAMI_CACHE").unwrap(), "off");
    for request in io::stdin().lock().lines() {
        let line = request.unwrap();
        let response = thread::Builder::new()
            .stack_size(64 << 20)
            .spawn(move || execute(&line))
            .unwrap()
            .join()
            .unwrap();
        println!("{response}");
        io::stdout().flush().unwrap();
    }
}

fn execute(line: &str) -> String {
    const DEPTH: usize = 65536;
    let (mode, name) = line.split_once('\t').unwrap();
    let path = PathBuf::from(name)
        .with_extension("yu")
        .canonicalize()
        .unwrap();
    let p = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(fs::read_to_string(&path).unwrap().into(), Some(&path))
        .unwrap();
    let (wall, cpu, out) = match mode {
        "run" => {
            let mut out = Vec::new();
            let cpu = cpu_ns();
            let start = Instant::now();
            p.run_with_args(&mut out, DEPTH, Host::Native, &[]).unwrap();
            (start.elapsed().as_nanos(), cpu_ns() - cpu, out)
        }
        // A separate first call after all samples verifies the expected route.
        "check" => {
            let (out, r) = p.evaluate_ssa(DEPTH).unwrap();
            assert_eq!(
                (r.ssa_native_builds, r.ssa_native_hits, r.ssa_native_steps),
                (0, 0, 0),
                "{name}"
            );
            (0, 0, out)
        }
        _ => panic!("invalid command"),
    };
    let answer = std::str::from_utf8(&out)
        .unwrap()
        .strip_suffix('\n')
        .unwrap();
    assert!(!answer.contains(['\n', '\r', '\t']));
    format!("{wall}\t{cpu}\t{answer}")
}

fn cpu_ns() -> i64 {
    let mut t = libc::timespec {
        tv_sec: 0,
        tv_nsec: 0,
    };
    // SAFETY: the clock writes one timespec to this live local.
    assert_eq!(
        unsafe { libc::clock_gettime(libc::CLOCK_PROCESS_CPUTIME_ID, &mut t) },
        0
    );
    t.tv_sec * 1_000_000_000 + t.tv_nsec
}
