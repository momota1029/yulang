//! Measure the same compiler callback as the native CLI without executing a job.
use std::{fs, io::Write, path::Path, sync::Arc, time::Instant};
use yu_core::effect::nominal::syntax::script::{RunInput, RunTarget};

fn main() {
    let path = Path::new("article.yu");
    let text: Arc<str> = fs::read_to_string(path).unwrap().into();
    let mut warnings = 0;
    let start = Instant::now();
    let input = RunInput::standard(&text, Some(path), true, false).unwrap();
    let prelude = start.elapsed();
    #[cfg(print_cache)]
    let input = input.for_print();
    let prepared = start.elapsed();
    input
        .warn(&mut |_| warnings += 1)
        .execute(|target| {
            let ready = start.elapsed();
            let RunTarget::Script(script, Some(literals)) = target else {
                panic!("expected a print program");
            };
            println!(
                "{} {} {} {}",
                prelude.as_nanos(),
                (prepared - prelude).as_nanos(),
                (ready - prepared).as_nanos(),
                script.control_words()
            );
            let mut out = std::io::stdout().lock();
            for literal in literals {
                out.write_all(&literal.len().to_le_bytes()).unwrap();
                out.write_all(literal.as_bytes()).unwrap();
            }
            Ok(Vec::new())
        })
        .unwrap();
    assert_eq!(warnings, 0);
}
