//! Run the actual entry with a fresh machine and compare observation
//! separately. Keep the system allocator for native memory checks.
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
                assert_eq!(p.observe(65_536).unwrap().0, expected);
                Ok(Vec::new())
            })
            .unwrap();
    }
}
