//! Use a separately computed answer for inputs too large to replay the full tree.
use std::sync::Arc;
use std::{fs, path::PathBuf};
use yu_core::effect::nominal::syntax::script::{RunInput, RunTarget};

fn main() {
    for path in std::env::args_os().skip(1).map(PathBuf::from) {
        let source: Arc<str> = fs::read_to_string(&path).unwrap().into();
        let expected = fs::read(path.with_extension("out")).unwrap();
        RunInput::standard(&source, Some(&path), true, true)
            .unwrap()
            .execute(|target| {
                let RunTarget::Registers(p) = target else {
                    panic!("expected registers")
                };
                assert_eq!(p.run(65_536).unwrap(), expected);
                Ok(Vec::new())
            })
            .unwrap();
    }
}
