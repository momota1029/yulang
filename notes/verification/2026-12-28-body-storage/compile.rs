//! Time compilation and releasing the compiled script separately.
use std::{
    collections::BTreeSet,
    env, fs,
    io::{self, BufRead},
    path::PathBuf,
    sync::Arc,
    time::Instant,
};
use yu_core::effect::nominal::syntax::Prelude;

#[global_allocator]
static ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;

fn main() {
    let mut args = env::args_os().skip(1);
    let source = PathBuf::from(args.next().unwrap());
    let output = PathBuf::from(args.next().unwrap());
    let text: Arc<str> = fs::read_to_string(&source).unwrap().into();
    let lib = Prelude::standard().unwrap();
    println!("ready");
    for line in io::stdin().lock().lines() {
        line.unwrap();
        let mut literals = BTreeSet::new();
        let start = Instant::now();
        let script = lib
            .compile_with_math_literals(text.clone(), &source, "paper", "site", |s| {
                literals.insert(s.to_owned());
            })
            .unwrap();
        let compile = start.elapsed().as_nanos();
        let words = script.control_words();
        let start = Instant::now();
        drop(script);
        let release = start.elapsed().as_nanos();
        fs::write(&output, format!("{words} {literals:?}")).unwrap();
        println!("{compile} {release}");
    }
}
