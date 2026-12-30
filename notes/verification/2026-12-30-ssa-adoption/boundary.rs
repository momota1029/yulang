//! Each file gets a fresh thread-local code cache. Test past work across activations.
use std::{env, fs, path::PathBuf};
use yu_core::effect::nominal::syntax::Prelude;

fn main() {
    let jit = env::args().nth(1).unwrap() == "jit";
    let path = PathBuf::from(env::args_os().nth(2).unwrap());
    let src = fs::read_to_string(&path).unwrap();
    let expected = fs::read(path.with_extension("out")).unwrap();
    let counts = fs::read_to_string(path.with_extension("counts")).unwrap();
    let values: Vec<usize> = counts
        .split_whitespace()
        .map(|n| n.parse().unwrap())
        .collect();
    let [steps, stops, native] = values[..] else {
        panic!()
    };
    let p = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    assert_eq!(p.observe(65536).unwrap().0, expected);
    let (actual, r) = p.evaluate_ssa(65536).unwrap();
    assert_eq!(actual, expected);
    assert_eq!(
        (r.ssa_steps, r.ssa_requests, r.ssa_stops),
        (steps, steps, stops)
    );
    assert_eq!(r.ssa_native_steps, if jit { native } else { 0 });
    assert_eq!(r.ssa_native_builds, usize::from(jit && native != 0));
    assert_eq!(r.ssa_rollbacks, 0);
    assert_eq!((r.ssa_plan_builds, r.ssa_plan_hits), (1, 3));
    assert_eq!(p.run(65536).unwrap(), expected);
    println!(
        "{}\t{}\t{}\t{}",
        path.file_stem().unwrap().to_string_lossy(),
        steps,
        stops,
        r.ssa_native_steps
    );
}
