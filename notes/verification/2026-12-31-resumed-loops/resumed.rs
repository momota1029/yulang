//! Check the answer and committed work separately from timing.
use std::{env, fs, path::PathBuf};
use yu_core::effect::nominal::syntax::Prelude;

fn main() {
    let lib = Prelude::standard().unwrap();
    println!("case\tprior_runs\tlocal\tresumed\tnative\tssa\ttrace_local\trequests\tanswer");
    for path in env::args_os().skip(1).map(PathBuf::from) {
        let name = path.file_stem().unwrap().to_str().unwrap();
        let answer = fs::read(path.with_extension("out")).unwrap();
        let p = lib
            .compile_cps_program_at(fs::read_to_string(&path).unwrap().into(), None)
            .unwrap();
        let (reference, t) = p.observe(65536).unwrap();
        assert_eq!(reference, answer);
        for prior in 0..=16 {
            let (out, r) = p.evaluate_ssa(65536).unwrap();
            assert_eq!(out, answer, "{name} {prior}");
            if matches!(prior, 0 | 16) {
                println!(
                    "{name}\t{prior}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
                    r.local_steps,
                    r.resumed_steps,
                    r.local_native_steps,
                    r.ssa_steps,
                    t.local_steps,
                    t.requests,
                    std::str::from_utf8(&out).unwrap().trim()
                );
            }
        }
    }
}
