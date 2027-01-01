use std::{env, fs, path::PathBuf};
use yu_core::effect::nominal::syntax::Prelude;

fn main() {
    let lib = Prelude::standard().unwrap();
    for path in env::args_os().skip(1).map(PathBuf::from) {
        let text = fs::read_to_string(&path).unwrap();
        let case = path.file_stem().unwrap().to_str().unwrap();
        eprintln!("CASE {case}");
        let checked = lib.check_at(text.into(), Some(&path), false).unwrap();
        println!("{case} {checked:?}");
        eprintln!("END");
    }
}
