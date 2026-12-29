//! Count the emitted control instructions without executing the manuscript.
use std::{fs, path::Path, sync::Arc};
use yu_core::effect::nominal::syntax::{Prelude, script::ManuscriptSession};

fn main() {
    std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(|| {
            let lib = Prelude::standard().unwrap();
            for name in ["paths", "graphics"] {
                let path = format!("examples/yumark_{name}/main.yu");
                let path = Path::new(&path);
                let text: Arc<str> = fs::read_to_string(path).unwrap().into();
                let print = lib
                    .compile_with_math_literals(text.clone(), path, "paper", "site", |_| {})
                    .unwrap()
                    .control_words();
                let mut editor = ManuscriptSession::new(path, "paper", "site");
                let (script, reused) = editor.compile(text, |_| {}).unwrap();
                assert!(!reused);
                println!("{name} {print} {}", script.control_words());
            }
        })
        .unwrap()
        .join()
        .unwrap();
}
