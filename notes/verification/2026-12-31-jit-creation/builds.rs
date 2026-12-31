//! Compare fresh function shapes separately from CLI and type checking.
use std::{
    fs,
    io::{self, BufRead, Write},
    path::Path,
    time::Instant,
};
use yu_core::effect::nominal::syntax::Prelude;

fn main() {
    let lib = Prelude::standard().unwrap();
    println!("ready");
    for line in io::stdin().lock().lines() {
        let name = line.unwrap();
        let path = Path::new(&name);
        let src = fs::read_to_string(path.with_extension("yu")).unwrap();
        let expected = fs::read(path.with_extension("out")).unwrap();
        let p = lib.compile_cps_program_at(src.into(), None).unwrap();
        let row = name.starts_with("bank");
        let mut steps = 0;
        let mut builds = 0;
        let mut bytes = 0;
        let mut generated = 0;
        let mut first = 0;
        let mut elapsed = Vec::new();
        for run in 1..=if row { 16 } else { 48 } {
            let start = Instant::now();
            let (output, r) = p.evaluate_ssa(65536).unwrap();
            elapsed.push(start.elapsed().as_nanos());
            assert_eq!(output, expected);
            if row {
                assert_eq!(r.local_native_steps, if run < 8 { 0 } else { 5000 });
            }
            let w = &r.walk_native;
            let n = w.builds + r.ssa_native_builds;
            if first == 0 && (n != 0 || r.local_native_steps != 0) {
                first = run;
            }
            generated += w.build_nanos + r.ssa_native_build_nanos;
            bytes += w.code_bytes + r.ssa_native_code_bytes;
            builds += n;
            steps += w.steps + r.ssa_native_steps + r.local_native_steps;
        }
        assert!(steps > 0 && first > 0);
        if !row {
            assert!(bytes > 0 && builds > 0);
        }
        let total = elapsed.iter().sum::<u128>();
        let event = elapsed[first - 1];
        let mut tail = elapsed[elapsed.len() - 7..].to_vec();
        tail.sort_unstable();
        println!(
            "{name},{first},{steps},{builds},{bytes},{generated},{event},{},{total}",
            tail[3]
        );
        io::stdout().flush().unwrap();
    }
}
