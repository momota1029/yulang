//! Delimit one execution for inclusive Callgrind counts.
use std::{env, fs, path::PathBuf, sync::Arc};
use yu_core::effect::nominal::syntax::script::{Host, RunInput, RunTarget};

#[inline(never)]
fn measured<R>(run: impl FnOnce() -> R) -> R {
    std::hint::black_box(run())
}

fn main() {
    let path = PathBuf::from(env::args_os().nth(1).unwrap())
        .canonicalize()
        .unwrap();
    let src: Arc<str> = fs::read_to_string(&path).unwrap().into();
    let input = RunInput::standard(&src, Some(&path), true, true).unwrap();
    let mut entered = false;
    let _ = input
        .execute(|target| {
            let RunTarget::Registers(p) = target else {
                panic!("expected the CLI's register path")
            };
            let mut first = Vec::new();
            let mut second = Vec::new();
            p.run_with_args(&mut first, 65536, Host::Native, &[])?;
            measured(|| p.run_with_args(&mut second, 65536, Host::Native, &[]))?;
            assert_eq!(first, second);
            print!("{}", std::str::from_utf8(&second).unwrap());
            entered = true;
            Ok(Vec::new())
        })
        .unwrap();
    assert!(entered);
}
