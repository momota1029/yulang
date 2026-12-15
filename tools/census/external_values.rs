//! Report the checked value interface for consumers in another band.
use std::{env, fs, path::PathBuf};
use yu_core::effect::nominal::syntax::Prelude;

fn main() {
    let file = PathBuf::from(env::args_os().nth(1).expect("script path"));
    let src = fs::read_to_string(&file).unwrap();
    let script = Prelude::standard()
        .unwrap()
        .compile_at(src.into(), Some(&file), false)
        .unwrap();
    for (name, scheme) in script.external_value_schemes() {
        println!("{name}: {scheme}");
    }
}
