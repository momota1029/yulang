use std::{env, fs, path::Path, sync::Arc};
use yu_core::effect::nominal::syntax::{Prelude, script::ManuscriptSession};
unsafe extern "C" {
    fn sample_begin();
    fn sample_end();
    fn set_mode(n: i32);
}
fn main() {
    let lib = Prelude::standard().unwrap();
    let mut args = env::args().skip(1);
    let paper: Arc<str> = fs::read_to_string(args.next().unwrap()).unwrap().into();
    let files = args
        .map(|path| {
            let text: Arc<str> = fs::read_to_string(&path).unwrap().into();
            (path, text)
        })
        .collect::<Vec<_>>();
    for i in 0..4 {
        if i == 1 {
            unsafe { sample_begin() }
        }
        for (file, text) in &files {
            unsafe { set_mode(1) }
            let script = lib
                .compile_at(text.clone(), Some(Path::new(file)), false)
                .unwrap();
            unsafe { set_mode(0) }
            std::hint::black_box(script);
        }
        let mut session = ManuscriptSession::new(Path::new("paper.yu"), "paper", "site");
        unsafe { set_mode(2) }
        let _ = session.compile(paper.clone(), |_| {}).unwrap();
        unsafe { set_mode(0) }
    }
    unsafe { sample_end() }
}
