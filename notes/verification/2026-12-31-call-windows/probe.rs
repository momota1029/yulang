//! Check actual execution against the instrumented VM. Counters come from the latter.
use std::{env, fs, path::PathBuf};
use yu_core::effect::nominal::syntax::Prelude;

fn main() {
    let lib = Prelude::standard().unwrap();
    println!("case\tcalls\tstrict\ttails\tcopied\treused\tssa\tlocal\tresult");
    for file in env::args_os().skip(1).map(PathBuf::from) {
        let name = file.file_stem().unwrap().to_str().unwrap();
        let src = fs::read_to_string(&file).unwrap();
        let plan = lib
            .compile_cps_program_at(src.into(), None)
            .unwrap_or_else(|e| panic!("{name}: {e:?}"));
        let (bytes, t) = plan.observe(65536).unwrap();
        let (actual, r) = plan.evaluate_ssa(65536).unwrap();
        assert_eq!(bytes, actual, "{name}");
        println!(
            "{name}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{:?}",
            t.calls,
            t.strict_calls,
            t.tails,
            t.copied_items,
            t.reused_lists,
            r.ssa_steps,
            r.local_steps,
            String::from_utf8(bytes).unwrap()
        );
    }
}
