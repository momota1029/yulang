//! Fresh process and Program per input. Every invocation uses a new VM.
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
        let (answer, r) = p.evaluate_ssa(65536).unwrap();
        let ns = start.elapsed().as_nanos();
        assert_eq!(answer, expected);
        let stats = [
            r.ssa_native_builds as u128,
            r.ssa_native_hits as u128,
            r.ssa_native_build_nanos,
            r.ssa_native_code_bytes as u128,
        ];
        let [builds, hits, build_ns, size] = stats;
        #[cfg(candidate)]
        let (converted, reused) = (r.ssa_plan_builds, r.ssa_plan_hits);
        #[cfg(not(candidate))]
        let (converted, reused) = (0, 0);
        println!(
            "{trial} {ns} {} {compile} {builds} {hits} {build_ns} {size} {converted} {reused} {} {} {} {} {}",
            std::str::from_utf8(&answer).unwrap().trim(),
            r.ssa_steps,
            r.ssa_requests,
            r.ssa_stops,
            r.ssa_native_steps,
            r.ssa_rollbacks,
        );
    }
    assert_eq!(p.run(65536).unwrap(), expected);
}
