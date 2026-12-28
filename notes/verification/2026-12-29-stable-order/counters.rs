// Keep observation mode out of timed calls. An import needs the same
// RunInput entry as the CLI, including standard library resolution.
use std::{path::PathBuf, sync::Arc};
use yu_core::effect::nominal::syntax::script::{RunInput, RunTarget};

fn main() {
    for arg in std::env::args_os().skip(1) {
        let path = PathBuf::from(arg);
        let source: Arc<str> = std::fs::read_to_string(&path).unwrap().into();
        let expected = std::fs::read(path.with_extension("out")).unwrap();
        RunInput::standard(&source, Some(&path), true, true)
            .unwrap()
            .execute(|target| {
                let RunTarget::Registers(p) = target else {
                    panic!("expected register machine")
                };
                let (bytes, r) = p.observe(65_536).unwrap();
                assert_eq!(bytes, expected);
                println!(
                    "{} local={} native={} stops={} checked={} grouped={} copied={}",
                    path.file_name().unwrap().to_string_lossy(),
                    r.local_steps,
                    r.local_native_steps,
                    r.local_stops,
                    r.checked_steps,
                    r.grouped_steps,
                    r.copied_items
                );
                Ok(Vec::new())
            })
            .unwrap();
    }
}
