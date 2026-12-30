//! Inspect the exact control programs with the CLI's entry point, outside the timer.
use std::{env, fs, path::PathBuf};
use yu_core::effect::nominal::syntax::script::{RunInput, RunTarget};

fn main() {
    println!("case\tplans\thits\tsteps\trequests\tnative\trollbacks\tresult");
    for path in env::args_os().skip(1).map(PathBuf::from) {
        let path = path.canonicalize().unwrap();
        let name = path.file_stem().unwrap().to_str().unwrap();
        let src = fs::read_to_string(&path).unwrap().into();
        let input = RunInput::standard(&src, Some(&path), true, true).unwrap();
        input
            .execute(|target| {
                let RunTarget::Registers(p) = target else {
                    panic!("unexpected target for {name}")
                };
                let (out, r) = p.evaluate_ssa(65536).unwrap();
                assert_eq!(p.observe(65536).unwrap().0, out);
                let answer = std::str::from_utf8(&out).unwrap().trim_end();
                println!(
                    "{name}\t{}\t{}\t{}\t{}\t{}\t{}\t{answer}",
                    r.ssa_plan_builds,
                    r.ssa_plan_hits,
                    r.ssa_steps,
                    r.ssa_requests,
                    r.ssa_native_steps,
                    r.ssa_rollbacks
                );
                Ok(Vec::new())
            })
            .unwrap();
    }
}
