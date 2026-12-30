//! Exercise the depth budget on both ordinary and observed register entries.
use std::{env, fs, path::PathBuf};
use yu_core::effect::nominal::syntax::Prelude;

fn main() {
    let lib = Prelude::standard().unwrap();
    let mut count = 0;
    for path in env::args_os().skip(1).map(PathBuf::from) {
        let key = path.file_stem().unwrap().to_str().unwrap();
        let src = fs::read_to_string(&path).unwrap();
        let p = lib.compile_cps_program_at(src.into(), None).unwrap();
        for depth in [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 16] {
            let actual = p.run(depth);
            let seen = p.observe(depth).map(|v| v.0);
            assert_eq!(actual, seen, "{key} at depth {depth}");
            match actual {
                Ok(v) => println!("{key}\t{depth}\tok\t{:?}", std::str::from_utf8(&v).unwrap()),
                Err(error) => println!("{key}\t{depth}\terr\t{error:?}"),
            }
            count += 1;
        }
    }
    eprintln!("{count} checks");
}
