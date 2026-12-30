//! Probe one untimed call per daily source. Keep unrelated imports intact.
use std::{env, fs, path::PathBuf};
use yu_core::effect::nominal::syntax::Prelude;

fn main() {
    let lib = Prelude::standard().unwrap();
    println!("case\tsteps\trequests\tnative\trollbacks\tresult");
    for path in env::args_os().skip(1).map(PathBuf::from) {
        let name = path.file_stem().unwrap().to_str().unwrap();
        let src = fs::read_to_string(&path).unwrap();
        let (setup, tail) = src.split_once("my a0_ = clock::now()\n").unwrap();
        let once = tail.lines().next().unwrap();
        assert!(once.starts_with("say:"));
        let setup = setup.strip_prefix("use std::time::*\n").unwrap_or(setup);
        let program = match lib.compile_cps_program_at(format!("{setup}{once}\n").into(), None) {
            Ok(p) => p,
            Err(e) => {
                println!("{name}\t-\t-\t-\t-\t{e:?}");
                continue;
            }
        };
        let (out, r) = program.evaluate_ssa(65536).unwrap();
        assert_eq!(program.observe(65536).unwrap().0, out);
        let answer = std::str::from_utf8(&out).unwrap().trim_end();
        println!(
            "{name}\t{}\t{}\t{}\t{}\t{answer}",
            r.ssa_steps, r.ssa_requests, r.ssa_native_steps, r.ssa_rollbacks
        );
    }
}
