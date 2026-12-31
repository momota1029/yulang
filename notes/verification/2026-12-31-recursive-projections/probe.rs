//! Inspect native execution separately from wall timings, with the same number of calls.
use std::{env, fs, path::PathBuf};
use yu_core::effect::nominal::syntax::Prelude;

fn main() {
    let prelude = Prelude::standard().unwrap();
    println!(
        "case\tfirst_build\tbuilds\tbuild_ns\tbytes\tcold_calls\tcalls\tsteps\tresumed\tcuts\tmisses\tinterpreted\tdecoded\treplayed\trestarts"
    );
    for path in env::args_os().skip(1).map(PathBuf::from) {
        let src = fs::read_to_string(&path).unwrap();
        let name = path.file_stem().unwrap().to_str().unwrap();
        let answer = fs::read(path.with_extension("out")).unwrap();
        let p = prelude.compile_cps_program_at(src.into(), None).unwrap();
        let mut first = 0;
        let (mut builds, mut time, mut bytes, mut cold) = (0, 0, 0, 0);
        let mut expected_steps = 0;
        for i in 1..=112 {
            let (text, report) = p.evaluate_ssa(65536).unwrap();
            assert_eq!(text, answer, "{name} run {i}");
            let r = report.walk_native;
            if r.builds > 0 && first == 0 {
                first = i;
            }
            builds += r.builds;
            time += r.build_nanos;
            bytes += r.code_bytes;
            if i == 1 {
                cold = r.calls;
                expected_steps = r.steps + r.interpreted;
            }
            assert_eq!(r.steps + r.interpreted, expected_steps, "{name} run {i}");
            if i == 112 {
                println!(
                    "{name}\t{first}\t{builds}\t{time}\t{bytes}\t{cold}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
                    r.calls,
                    r.steps,
                    r.resumed,
                    r.cuts,
                    r.misses,
                    r.interpreted,
                    r.decoded,
                    r.replayed,
                    r.restarts
                );
            }
        }
    }
}
