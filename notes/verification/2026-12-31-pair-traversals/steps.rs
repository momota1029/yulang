//! Count completed iterations separately from the timed runs.
use std::{env, fs, path::PathBuf};
use yu_core::effect::nominal::syntax::Prelude;

fn main() {
    const DEPTH: usize = 65536;
    let prelude = Prelude::standard().unwrap();
    println!("case\tsteps\tnative\trequests\tstops\trollbacks");
    for path in env::args_os().skip(1).map(PathBuf::from) {
        let name = path.file_stem().unwrap().to_str().unwrap();
        let answer = fs::read(path.with_extension("out")).unwrap();
        let p = prelude
            .compile_cps_program_at(fs::read_to_string(&path).unwrap().into(), None)
            .unwrap();
        for _ in 0..16 {
            assert_eq!(p.run(DEPTH).unwrap(), answer);
        }
        let (out, r) = p.evaluate_ssa(DEPTH).unwrap();
        assert_eq!(out, answer);
        println!(
            "{name}\t{}\t{}\t{}\t{}\t{}",
            r.ssa_steps, r.ssa_native_steps, r.ssa_requests, r.ssa_stops, r.ssa_rollbacks
        );
    }
}
