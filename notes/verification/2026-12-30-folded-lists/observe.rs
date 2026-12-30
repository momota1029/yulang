//! Inspect a separate execution so the counters do not affect timings.
use std::{env, fs, path::PathBuf, sync::Arc};
use yu_core::effect::nominal::syntax::script::{RunInput, RunTarget};

fn main() {
    println!("case\tcopied\treused\toutput");
    for path in env::args_os().skip(1).map(PathBuf::from) {
        let path = path.canonicalize().unwrap();
        let src: Arc<str> = fs::read_to_string(&path).unwrap().into();
        let stem = path.file_stem().unwrap().to_str().unwrap();
        let job = RunInput::standard(&src, Some(&path), true, true).unwrap();
        job.execute(|target| {
            let RunTarget::Registers(p) = target else {
                panic!("expected registers for {stem}")
            };
            let fast = p.run(65_536).unwrap();
            let (out, stats) = p.observe(65_536).unwrap();
            assert_eq!(out, fast, "{stem}");
            println!(
                "{stem}\t{}\t{}\t{:?}",
                stats.copied_items,
                stats.reused_lists,
                String::from_utf8(out).unwrap()
            );
            Ok(Vec::new())
        })
        .unwrap();
    }
}
