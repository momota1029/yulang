//! Compare the script, normal and observed register entries for each case.
use std::{env, fs, path::PathBuf};
use yu_core::effect::nominal::syntax::{Prelude, script::Host};

fn main() {
    let lib = Prelude::standard().unwrap();
    let mut failed = 0;
    println!("case\tsteps\tlocal_native\tcertified\tstreamed\tnative\tresult");
    for path in env::args_os().skip(1).map(PathBuf::from) {
        let src = fs::read_to_string(&path).unwrap();
        let key = path.file_stem().unwrap().to_str().unwrap();
        let (script, p) = match lib.compile_cps_at(src.into(), None) {
            Ok(x) => x,
            Err(e) => {
                eprintln!("{key}: {e:?}");
                failed += 1;
                continue;
            }
        };
        let mut text = Vec::new();
        let outcome = script.run_with_host(&mut text, 65536, Host::Preview);
        let fast = p.run(65536);
        match (outcome, fast, p.observe(65536)) {
            (Ok(_), Ok(f), Ok((out, t))) => {
                assert_eq!(text, f, "{key}");
                assert_eq!(text, out, "{key}");
                println!(
                    "{key}\t{}\t{}\t{}\t{}\t{}\t{:?}",
                    t.local_steps,
                    t.local_native_steps,
                    t.certified_steps,
                    t.streamed_steps,
                    t.native_steps,
                    String::from_utf8(out).unwrap()
                );
            }
            (Err(e), Err(x), Err(y)) => {
                assert_eq!(format!("{x:?}"), format!("{y:?}"), "{key}");
                assert_eq!(format!("{e:?}"), format!("{x:?}"), "{key}");
                println!("{key}\t-\t-\t-\t-\t-\t{e:?}");
            }
            (a, b, c) => panic!("{key} {a:?} {b:?} {c:?}"),
        }
    }
    assert_eq!(failed, 0);
}
