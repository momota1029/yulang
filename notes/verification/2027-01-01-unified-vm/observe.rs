//! Compare complete results, errors and observation reports in separate
//! binaries. Exclude only elapsed native compilation time.
use std::{env, fs, path::PathBuf};
use yu_core::effect::nominal::syntax::script::{RunInput, RunTarget};

fn main() {
    for file in env::args_os().skip(1).map(PathBuf::from) {
        let code = fs::read_to_string(&file).unwrap().into();
        let input = RunInput::standard(&code, Some(&file), true, true).unwrap();
        let name = file.file_stem().unwrap().to_str().unwrap();
        let group = file
            .parent()
            .unwrap()
            .file_name()
            .unwrap()
            .to_str()
            .unwrap();
        input
            .execute(|target| {
                let RunTarget::Registers(p) = target else {
                    panic!("not registered: {file:?}")
                };
                for depth in [0, 1, 2, 8, 65536] {
                    let observed = p.observe(depth).map(|(output, mut r)| {
                        r.ssa_native_build_nanos = 0;
                        (output, r)
                    });
                    let ordinary = p.run(depth);
                    println!("{group}/{name}\t{depth}\t{ordinary:?}\t{observed:?}");
                }
                Ok(vec![])
            })
            .unwrap();
    }
}
