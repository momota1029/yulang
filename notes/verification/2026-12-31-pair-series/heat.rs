//! On a fresh thread, a direct first execution prepares no SSA plan.
//! Subsequent complete traversals must still earn native execution.
use std::{env, fs, path::PathBuf};
use yu_core::effect::nominal::syntax::Prelude;

fn main() {
    let path = PathBuf::from(env::args_os().nth(1).unwrap());
    let prelude = Prelude::standard().unwrap();
    let program = || {
        prelude
            .compile_cps_program_at(fs::read_to_string(&path).unwrap().into(), None)
            .unwrap()
    };
    let p = program();
    println!("run\tplans\treuse\tcompiles\thits\tnative_steps");
    for i in 1..=11 {
        let (out, r) = p.evaluate_ssa(65536).unwrap();
        assert_eq!(out, b"4096\n");
        println!(
            "{i}\t{}\t{}\t{}\t{}\t{}",
            r.ssa_plan_builds,
            r.ssa_plan_hits,
            r.ssa_native_builds,
            r.ssa_native_hits,
            r.ssa_native_steps
        );
        assert_eq!(r.ssa_plan_builds, usize::from(i == 2));
        assert_eq!(r.ssa_plan_hits, usize::from(i > 2));
        assert_eq!(r.ssa_native_steps, if i < 10 { 0 } else { 4096 });
    }
    let (out, r) = program().evaluate_ssa(65536).unwrap();
    assert_eq!(out, b"4096\n");
    assert_eq!((r.ssa_native_hits, r.ssa_native_steps), (1, 4096));
    println!(
        "fresh\t{}\t{}\t{}\t{}\t{}",
        r.ssa_plan_builds,
        r.ssa_plan_hits,
        r.ssa_native_builds,
        r.ssa_native_hits,
        r.ssa_native_steps
    );
}
