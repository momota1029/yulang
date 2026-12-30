//! Compare the same short loop with and without pre-existing machine code.
use std::{env, fs, path::PathBuf, time::Instant};
use yu_core::effect::nominal::syntax::Prelude;

fn main() {
    let path = PathBuf::from(env::args_os().nth(1).unwrap());
    let src = fs::read_to_string(&path).unwrap();
    let expected = fs::read(path.with_extension("out")).unwrap();
    let is_reply = path.file_stem().unwrap() == "reply";
    let generate = env::args().nth(2).unwrap() == "long";
    let mut seed = src.replace("say: many 1024", "say: many 1");
    let len: usize = if generate { 32768 } else { 64 };
    if generate {
        let bound = if is_reply { "0..<64:" } else { "0..<n:" };
        seed = seed.replacen(bound, "0..<32768:", 1);
    }
    let lib = Prelude::standard().unwrap();
    let p = lib.compile_cps_program_at(src.into(), None).unwrap();
    let q = lib.compile_cps_program_at(seed.into(), None).unwrap();
    let (answer, first) = p.evaluate_ssa(65536).unwrap();
    assert_eq!(answer, expected);
    assert_eq!((first.ssa_plan_builds, first.ssa_plan_hits), (1, 1023));
    assert_eq!(first.ssa_native_steps, 0);
    let (seed_answer, report) = q.evaluate_ssa(65536).unwrap();
    assert_eq!(seed_answer, q.observe(65536).unwrap().0);
    assert_eq!(report.ssa_steps, len);
    assert_eq!(report.ssa_native_builds, usize::from(generate));
    assert_eq!(report.ssa_native_steps, if generate { len } else { 0 });
    for trial in 0..16 {
        let start = Instant::now();
        let (answer, r) = p.evaluate_ssa(65536).unwrap();
        let ns = start.elapsed().as_nanos();
        assert_eq!(answer, expected);
        assert_eq!((r.ssa_plan_builds, r.ssa_plan_hits), (0, 1024));
        assert_eq!(r.ssa_native_builds, 0);
        assert_eq!(r.ssa_native_hits, if generate { 1024 } else { 0 });
        assert_eq!(r.ssa_native_steps, if generate { 65536 } else { 0 });
        assert_eq!(r.ssa_steps, 65536);
        assert_eq!(r.ssa_requests, if is_reply { 65536 } else { 0 });
        println!(
            "{trial} {ns} {} {}",
            report.ssa_native_build_nanos, r.ssa_native_steps
        );
    }
}
