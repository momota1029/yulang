//! Identify the same checked target as a native CLI file. Only invoke
//! observe on pure copies without a wall clock, never on timed inputs.
use std::{path::PathBuf, sync::Arc};
use yu_core::effect::nominal::syntax::Prelude;
use yu_core::effect::nominal::syntax::script::{RunInput, RunTarget};

fn main() {
    let mut args = std::env::args_os().skip(1);
    let mode = args.next().expect("routes or counts");
    for arg in args {
        let path = PathBuf::from(arg);
        let source: Arc<str> = std::fs::read_to_string(&path).unwrap().into();
        let name = path.file_stem().unwrap().to_string_lossy();
        let mut script = false;
        RunInput::standard(&source, Some(&path), true, true)
            .unwrap()
            .execute(|target| {
                match target {
                    RunTarget::Registers(p) => {
                        println!("{name} registers {}", p.instructions());
                        if mode == "counts" {
                            let (bytes, counts) = p.observe(65536).unwrap();
                            assert_eq!(bytes, std::fs::read(path.with_extension("out")).unwrap());
                            println!("{name} {counts:?}");
                        }
                    }
                    RunTarget::Script(..) => {
                        script = true;
                        println!("{name} script");
                    }
                }
                Ok(Vec::new())
            })
            .unwrap();
        if script && let Err(err) = Prelude::standard().unwrap().compile_debug_at(source, &path) {
            eprintln!("{name} {err:?}");
        }
    }
}
