//! Inspect path selection separately from timing. Run in a fresh process per version.
use std::{env, fs, path::PathBuf};
use yu_core::effect::nominal::syntax::Prelude;

fn main() {
    let prelude = Prelude::standard().unwrap();
    println!(
        "case\trun\tssa\tnative\trequests\tcuts\trollback\twalk\tcompiled\tresumed\treads\tlocal\treduced\tgrouped\tchecked\tresult"
    );
    for path in env::args_os().skip(1).map(PathBuf::from) {
        let src = fs::read_to_string(&path).unwrap();
        let name = path.file_stem().unwrap().to_str().unwrap();
        let p = match prelude.compile_cps_program_at(src.into(), None) {
            Ok(p) => p,
            Err(err) => panic!("{name}: {err:?}"),
        };
        let expected = p.observe(65536).unwrap().0;
        for i in 1..=8 {
            let (text, r) = p.evaluate_ssa(65536).unwrap();
            assert_eq!(text, expected, "{name} run {i}");
            if i == 1 || i == 8 {
                let w = r.walk_native;
                let answer = std::str::from_utf8(&text).unwrap().trim_end();
                println!(
                    "{name}\t{i}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{answer}",
                    r.ssa_steps,
                    r.ssa_native_steps,
                    r.ssa_requests,
                    r.ssa_stops,
                    r.ssa_rollbacks,
                    w.interpreted,
                    w.calls,
                    w.resumed,
                    w.replayed,
                    r.local_steps,
                    r.reduced,
                    r.grouped_steps,
                    r.checked_steps
                );
            }
        }
    }
}
