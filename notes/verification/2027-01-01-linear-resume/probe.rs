use std::{env, fs, path::PathBuf};
use yu_core::effect::nominal::syntax::script::{RunInput, RunTarget};

fn main() {
    println!(
        "case\trequests\tresumes\tshallow\tcaptures\tconsumed\trecycled\tforwarded\tsaved\trestored\tin_place"
    );
    for path in env::args_os().skip(1).map(PathBuf::from) {
        let text = fs::read_to_string(&path).unwrap().into();
        let expected = fs::read(path.with_extension("out")).unwrap();
        RunInput::standard(&text, Some(&path), true, true)
            .unwrap()
            .execute(|target| {
                let RunTarget::Registers(p) = target else {
                    panic!("not registers {path:?}")
                };
                let (result, r) = p.observe(65536).unwrap();
                assert_eq!(result, expected);
                assert_eq!(p.run(65536).unwrap(), expected);
                #[cfg(after)]
                let shallow = r.shallow_resumes;
                #[cfg(not(after))]
                let shallow = 0;
                println!(
                    "{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
                    path.file_stem().unwrap().to_str().unwrap(),
                    r.requests,
                    r.resumes,
                    shallow,
                    r.captures,
                    r.consumed,
                    r.recycled,
                    r.forwarded,
                    r.saved_registers,
                    r.restored_registers,
                    r.in_place
                );
                Ok(Vec::new())
            })
            .unwrap();
    }
}
