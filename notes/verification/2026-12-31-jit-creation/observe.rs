//! Scalar state loops report their native step count under observe().
use std::{env, fs, path::PathBuf};
use yu_core::effect::nominal::syntax::Prelude;

fn main() {
    let lib = Prelude::standard().unwrap();
    println!("case\tnative\tstops\tout");
    for path in env::args_os().skip(1).map(PathBuf::from) {
        let name = path.file_stem().unwrap().to_str().unwrap();
        let src = fs::read_to_string(&path).unwrap();
        let p = lib.compile_cps_program_at(src.into(), None).unwrap();
        let (out, report) = p.observe(65536).unwrap();
        assert_eq!(p.run(65536).unwrap(), out);
        println!(
            "{name}\t{}\t{}\t{:?}",
            report.local_native_steps,
            report.local_stops,
            String::from_utf8(out).unwrap()
        );
    }
}
