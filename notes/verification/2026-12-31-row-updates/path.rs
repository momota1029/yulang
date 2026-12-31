//! Inspect which part of each run used generated code. Tests use the
//! uninstrumented VM because observe() retains individual row operations.
use std::{env, fs, path::PathBuf};
use yu_core::effect::nominal::syntax::Prelude;

fn main() {
    let lib = Prelude::standard().unwrap();
    println!("case\trun\tnative_steps\tresult");
    for path in env::args_os().skip(1).map(PathBuf::from) {
        let name = path.file_stem().unwrap().to_str().unwrap();
        let src = fs::read_to_string(&path).unwrap();
        let p = lib.compile_cps_program_at(src.into(), None).unwrap();
        let expected = p.observe(65536).unwrap().0;
        for i in 0..12 {
            let (actual, t) = p.evaluate_ssa(65536).unwrap();
            assert_eq!(actual, expected, "{name}");
            println!(
                "{name}\t{i}\t{}\t{:?}",
                t.local_native_steps,
                String::from_utf8(actual).unwrap()
            );
        }
    }
}
