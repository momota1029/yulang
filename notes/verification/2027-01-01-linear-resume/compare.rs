//! Compare output, request routing and the order of handler selections.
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
                    let ordinary = p.run(depth);
                    let observed = p.observe(depth);
                    assert_eq!(
                        ordinary.as_ref(),
                        observed.as_ref().map(|x| &x.0),
                        "{name} at depth {depth}"
                    );
                    let events =
                        observed.map(|(_, r)| (r.requests, r.resumes, r.forwarded, r.chosen));
                    println!("{group}/{name}\t{depth}\t{ordinary:?}\t{events:?}");
                }
                Ok(vec![])
            })
            .unwrap();
    }
}
