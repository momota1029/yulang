use std::{env, fs, path::Path};
use yu_core::effect::nominal::syntax::Prelude;
fn main() {
    let lib = Prelude::standard().unwrap();
    for pass in 1..=2 {
        for (i, name) in env::args().skip(1).enumerate() {
            eprintln!("CASE {pass} {i}");
            let src = fs::read_to_string(&name).unwrap();
            let result = lib.check_at(src.into(), Some(Path::new(&name)), false);
            assert!(result.is_ok(), "{name} {result:?}");
        }
    }
}
