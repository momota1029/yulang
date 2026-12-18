//! Time complete script compilation separately from input, execution and teardown.
#[cfg(native_allocator)]
#[path = "../../../crates/yu-core/native/allocator.rs"]
mod allocator;
use std::{env, fs, path::Path, sync::Arc, time::Instant};
use yu_core::effect::nominal::syntax::{Prelude, script::ManuscriptSession};

fn main() {
    let mut paths = env::args().skip(1);
    let rounds: usize = paths.next().unwrap().parse().unwrap();
    let template = fs::read_to_string(paths.next().unwrap()).unwrap();
    let (header, _) = template.split_once("\n...\n").unwrap();
    let paths: Vec<_> = paths.collect();
    let start = Instant::now();
    let lib = Prelude::standard().unwrap();
    println!("prelude 0 {} 0", start.elapsed().as_nanos());
    for _ in 0..rounds {
        compile_round(lib, &paths, header);
    }
}

fn compile_round(lib: &Prelude, paths: &[String], header: &str) {
    let mut doc = ManuscriptSession::new(Path::new("paper.yu"), "paper", "site");
    for path in paths {
        let text: Arc<str> = fs::read_to_string(path).unwrap().into();
        let bytes = text.len();
        let start = Instant::now();
        let script = lib
            .compile_at(text, Some(Path::new(path)), false)
            .unwrap_or_else(|e| panic!("{path}: {e:?}"));
        println!(
            "{path} {bytes} {} {}",
            start.elapsed().as_nanos(),
            script.control_words()
        );
    }
    let mut text = String::from("my scale x y = if x < y: 2 * x + y else: x - y\n");
    for i in 0..1000 {
        text.push_str(&format!("my item{i} = scale {i} {}\n", 1000 - i));
    }
    let text: Arc<str> = text.into();
    let bytes = text.len();
    let start = Instant::now();
    let (script, types) = lib.inspect_script(text).unwrap();
    println!(
        "bindings {bytes} {} {}",
        start.elapsed().as_nanos(),
        script.control_words()
    );
    std::hint::black_box((script, types));
    for (index, expr) in ["x^2+1", "y^2+1", "x^2+2", "y^2+2"].iter().enumerate() {
        let formula = "$$x^2+1$$\n\n";
        let text: Arc<str> = format!(
            "{header}\n...\n{}$${expr}$$\n\n{}",
            formula.repeat(50),
            formula.repeat(49)
        )
        .into();
        let bytes = text.len();
        let start = Instant::now();
        let (script, reused) = doc.compile(text, |_| {}).unwrap();
        let elapsed = start.elapsed().as_nanos();
        assert_eq!(reused, index > 0);
        println!(
            "document{index} {bytes} {elapsed} {}",
            script.control_words()
        );
    }
}
