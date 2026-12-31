//! Inspect the same plan across fresh VMs outside the timing process.
use std::{env, fs, path::PathBuf};
use yu_core::effect::nominal::syntax::Prelude;

fn main() {
    let lib = Prelude::standard().unwrap();
    println!("case\tprior_runs\tlocal\tlocal_native\tssa_native\trequests\trollbacks");
    for path in env::args_os().skip(1).map(PathBuf::from) {
        let name = path.file_stem().unwrap().to_str().unwrap();
        let answer = fs::read(path.with_extension("out")).unwrap();
        let p = lib
            .compile_cps_program_at(fs::read_to_string(&path).unwrap().into(), None)
            .unwrap();
        for prior in 0..112 {
            let (out, r) = p.evaluate_ssa(65536).unwrap();
            assert_eq!(out, answer, "{name} {prior}");
            if matches!(
                prior,
                0 | 1 | 2 | 8 | 15 | 16 | 17 | 31 | 32 | 63 | 64 | 111
            ) {
                println!(
                    "{name}\t{prior}\t{}\t{}\t{}\t{}\t{}",
                    r.local_steps,
                    r.local_native_steps,
                    r.ssa_native_steps,
                    r.ssa_requests,
                    r.ssa_rollbacks
                );
            }
        }
    }
}
