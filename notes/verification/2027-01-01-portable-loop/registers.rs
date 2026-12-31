//! Count live values in the observed machine outside the timing experiment.
use std::{env, fs, path::PathBuf};
use yu_core::effect::nominal::syntax::Prelude;

fn main() {
    let prelude = Prelude::standard().unwrap();
    println!("case\tcode\tregisters\tcalls\tmarks");
    for path in env::args_os().skip(1).map(PathBuf::from) {
        let name = path.file_stem().unwrap().to_str().unwrap();
        let p = prelude
            .compile_cps_program_at(fs::read_to_string(&path).unwrap().into(), None)
            .unwrap();
        let (out, r) = p.observe(65536).unwrap();
        assert_eq!(out, fs::read(path.with_extension("out")).unwrap());
        println!(
            "{name}\t{}\t{}\t{}\t{}",
            p.instructions(),
            r.max_registers,
            r.max_returns,
            r.max_marks
        );
    }
}
