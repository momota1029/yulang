//! Compare both compiler entry points. Neither executes the job.
use std::{fs, path::Path, sync::Arc};
use yu_core::effect::nominal::syntax::{Prelude, script::ManuscriptSession};

fn main() {
    let lib = Prelude::standard().unwrap();
    for file in std::env::args().skip(1) {
        let path = Path::new(&file);
        let text: Arc<str> = fs::read_to_string(path).unwrap().into();
        let print = lib
            .compile_with_math_literals(text.clone(), path, "paper", "site", |_| {})
            .unwrap();
        let mut session = ManuscriptSession::new(path, "paper", "site");
        let (first, reused) = session.compile(text, |_| {}).unwrap();
        assert!(!reused);
        println!(
            "{}\t{}\t{}",
            path.parent()
                .unwrap()
                .file_name()
                .unwrap()
                .to_str()
                .unwrap(),
            print.control_words(),
            first.control_words()
        );
    }
}
