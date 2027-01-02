//! Inspect types and judgments. Never execute the generated program.
use std::{env, fs};
use yu_core::effect::nominal::syntax::{Cause, Prelude};

fn main() {
    let lib = Prelude::standard().unwrap();
    for path in env::args().skip(1) {
        let text = fs::read_to_string(&path).unwrap();
        for types in [false, true] {
            match lib.check_at(text.as_str().into(), None, types) {
                Ok((warnings, exports)) => {
                    assert!(warnings.is_empty(), "{warnings:?}");
                    print!("ok");
                    if !types {
                        assert!(exports.is_empty());
                    }
                    for (name, ty) in exports {
                        print!("\t{name}={}", ty.as_deref().unwrap_or("-"));
                    }
                }
                Err(e) if matches!(e.cause, Cause::InconsistentTypes) => {
                    print!("inconsistent");
                }
                Err(e) => panic!("{path} {e:?}"),
            }
            if !types {
                print!("\t");
            }
        }
        println!();
    }
}
