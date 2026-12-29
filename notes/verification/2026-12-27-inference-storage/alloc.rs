//! Compile one manuscript under DHAT with the system allocator.
use std::collections::BTreeSet;
use std::path::PathBuf;
use std::{env, fs, sync::Arc};
use yu_core::effect::nominal::syntax::Prelude;

fn main() {
    let source = PathBuf::from(env::args_os().nth(1).unwrap());
    let text: Arc<str> = fs::read_to_string(&source).unwrap().into();
    let lib = Prelude::standard().unwrap();
    let mut literals = BTreeSet::new();
    let script = lib
        .compile_with_math_literals(text, &source, "paper", "site", |s| {
            literals.insert(s.to_owned());
        })
        .unwrap();
    println!("{}", script.control_words());
}
