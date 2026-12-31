use std::{env, fs, path::PathBuf};
use yu_core::effect::nominal::syntax::Prelude;
fn main() {
    let lib = Prelude::standard().unwrap();
    println!("case\trun\tssa\tcompiled\tsends\tstops\trollbacks\tgrouped_trace\tnative_trace\tout");
    for path in env::args_os().skip(1).map(PathBuf::from) {
        let name = path.file_stem().unwrap().to_str().unwrap();
        let src = fs::read_to_string(&path).unwrap();
        let p = lib.compile_cps_program_at(src.into(), None).unwrap();
        for i in 1..=12 {
            let (actual, r) = p.evaluate_ssa(65536).unwrap();
            let (expected, t) = p.observe(65536).unwrap();
            assert_eq!(actual, expected, "{name}");
            println!(
                "{name}\t{i}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{:?}",
                r.ssa_steps,
                r.ssa_native_steps,
                r.ssa_requests,
                r.ssa_stops,
                r.ssa_rollbacks,
                t.grouped_steps,
                t.native_steps,
                String::from_utf8(actual).unwrap()
            );
        }
    }
}
