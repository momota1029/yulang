//! First execution is interpreted. Only the second can call the native decoder.
use std::{env, fs, path::PathBuf};
use yu_core::effect::nominal::syntax::Prelude;

fn main() {
    let path = PathBuf::from(env::args_os().nth(1).unwrap());
    let src = fs::read_to_string(&path).unwrap();
    let want = fs::read(path.with_extension("out")).unwrap();
    let p = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    for i in 0..2 {
        let (text, report) = p.evaluate_ssa(65536).unwrap();
        assert_eq!(want, text);
        let r = report.walk_native;
        assert_eq!(r.calls, i * 160);
        assert_eq!(r.misses, 0);
        assert_eq!(r.resumed, i * 40640);
        assert_eq!(r.steps + r.interpreted, 406720);
    }
}
