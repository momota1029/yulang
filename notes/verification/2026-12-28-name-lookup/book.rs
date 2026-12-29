use std::{env, fs, path::Path};
use yu_core::effect::nominal::syntax::{Prelude, script::Host};

fn main() {
    let output = env::args().nth(1).unwrap();
    let file = Path::new("examples/yumark_book/main.yu");
    let text = fs::read_to_string(file).unwrap();
    let script = Prelude::standard()
        .unwrap()
        .compile_at(text.into(), Some(file), false)
        .unwrap();
    for (kind, args) in [("paper", vec!["paper".to_owned()]), ("html", vec![])] {
        let mut out = vec![];
        script
            .run_with_args(&mut out, 512, Host::Native, &args)
            .unwrap();
        assert!(!out.is_empty());
        fs::write(format!("{output}.{kind}"), out).unwrap();
    }
}
