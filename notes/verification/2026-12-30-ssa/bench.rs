//! One checked input, fresh VM per run. Never time the counter query.
use std::{env, fs, path::PathBuf, time::Instant};
use yu_core::effect::nominal::syntax::Prelude;

fn main() {
    let path = PathBuf::from(env::args_os().nth(1).unwrap());
    let src = fs::read_to_string(&path).unwrap();
    let expected = fs::read(path.with_extension("out")).unwrap();
    let lib = Prelude::standard().unwrap();
    let before = Instant::now();
    let p = lib.compile_cps_program_at(src.into(), None).unwrap();
    println!("{}", before.elapsed().as_nanos());
    for _ in 0..if cfg!(long) { 72 } else { 6 } {
        let start = Instant::now();
        let out = p.run(65536).unwrap();
        let ns = start.elapsed().as_nanos();
        assert_eq!(out, expected);
        println!("{} {}", ns, std::str::from_utf8(&out).unwrap().trim());
    }
    #[cfg(trial)]
    {
        let (out, r) = p.evaluate_ssa(65536).unwrap();
        assert_eq!(out, expected);
        println!(
            "{} {} {} {}",
            r.ssa_steps, r.ssa_requests, r.ssa_native_steps, r.ssa_rollbacks
        );
    }
    #[cfg(not(trial))]
    println!("0 0 0 0");
}
