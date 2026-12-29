//! Tell an external perf recorder to sample only the warmed executions.
use std::fs::{self, File};
use std::io::{BufRead, BufReader, Write};
use std::path::PathBuf;
use std::sync::Arc;
use yu_core::effect::nominal::syntax::script::{RunInput, RunTarget};

fn main() {
    let mut args = std::env::args_os().skip(1);
    let path = PathBuf::from(args.next().unwrap());
    let n: usize = args.next().unwrap().to_str().unwrap().parse().unwrap();
    let mut ctl = File::options()
        .write(true)
        .open(args.next().unwrap())
        .unwrap();
    let mut ack = BufReader::new(File::open(args.next().unwrap()).unwrap());
    let mut signal = |cmd: &str| {
        writeln!(ctl, "{cmd}").unwrap();
        let mut response = String::new();
        ack.read_line(&mut response).unwrap();
        assert_eq!(response.trim_matches(['\0', '\n']), "ack");
    };
    let src: Arc<str> = fs::read_to_string(&path).unwrap().into();
    let expected = fs::read(path.with_extension("out")).unwrap();
    RunInput::standard(&src, Some(&path), true, true)
        .unwrap()
        .execute(|target| {
            let RunTarget::Registers(p) = target else {
                panic!("expected registers")
            };
            for _ in 0..3 {
                assert_eq!(p.run(65536).unwrap(), expected);
            }
            signal("enable");
            for _ in 0..n {
                assert_eq!(p.run(65536).unwrap(), expected);
            }
            signal("disable");
            Ok(Vec::new())
        })
        .unwrap();
}
