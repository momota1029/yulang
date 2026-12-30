//! Same compiled register entry and fresh VM per trial, with counters when available.
use std::{env, fs, path::PathBuf, time::Instant};
use yu_core::effect::nominal::syntax::Prelude;

fn main() {
    let path = PathBuf::from(env::args_os().nth(1).unwrap());
    let n: usize = env::args().nth(2).unwrap().parse().unwrap();
    let src = fs::read_to_string(&path).unwrap();
    let expected = fs::read(path.with_extension("out")).unwrap();
    let lib = Prelude::standard().unwrap();
    let start = Instant::now();
    let p = lib.compile_cps_program_at(src.into(), None).unwrap();
    let compile = start.elapsed().as_nanos();
    for trial in 0..n {
        let start = Instant::now();
        #[cfg(measured)]
        let (answer, r) = p.evaluate_ssa(65536).unwrap();
        #[cfg(not(measured))]
        let answer = p.run(65536).unwrap();
        let ns = start.elapsed().as_nanos();
        assert_eq!(answer, expected);
        #[cfg(measured)]
        let stats = [
            r.ssa_plan_builds,
            r.ssa_plan_hits,
            r.ssa_steps,
            r.ssa_requests,
            r.ssa_stops,
            r.ssa_rollbacks,
            r.ssa_native_steps,
            r.ssa_native_builds,
            r.ssa_native_hits,
            r.ssa_native_build_nanos as usize,
        ];
        #[cfg(not(measured))]
        let stats = [0_usize; 10];
        print!(
            "{trial} {ns} {} {compile}",
            std::str::from_utf8(&answer).unwrap().trim()
        );
        for v in stats {
            print!(" {v}");
        }
        println!();
    }
    assert_eq!(p.run(65536).unwrap(), expected);
}
