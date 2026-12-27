//! Use a common prelude, allocator and executable for the two solver paths.
use std::{collections::BTreeSet, fs, path::PathBuf, sync::Arc, time::Instant};
use yu_core::effect::nominal::syntax::Prelude;
use yu_core::paired::{AFTER, DEFAULTS, DRIVER};

#[global_allocator]
static ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;

fn main() {
    let lib = Prelude::standard().unwrap();
    println!(
        "task,trial,version,compile_ns,driver_ns,defaults_ns,driver_calls,defaults_calls,words"
    );
    for task in ["paths", "graphics"] {
        let source = PathBuf::from(format!("examples/yumark_{task}/main.yu"));
        let text: Arc<str> = fs::read_to_string(&source).unwrap().into();
        let mut expected = None;
        let mut counts = None;
        for trial in 0..=6 {
            for after in [trial % 2 == 0, trial % 2 != 0] {
                AFTER.set(after);
                DEFAULTS.set((0, 0));
                DRIVER.set((0, 0));
                let mut literals = BTreeSet::new();
                let start = Instant::now();
                let script = lib
                    .compile_with_math_literals(text.clone(), &source, "paper", "site", |s| {
                        literals.insert(s.to_owned());
                    })
                    .unwrap();
                let elapsed = start.elapsed().as_nanos();
                let (drivers, driver) = DRIVER.get();
                let (calls, defaults) = DEFAULTS.get();
                let words = script.control_words();
                let version = if after { "after" } else { "before" };
                println!(
                    "{task},{trial},{version},{elapsed},{driver},{defaults},{drivers},{calls},{words}"
                );
                assert!(drivers > 0 && calls > 0);
                // Prelude::standard is process-wide. Require an identical
                // workload on every timed pass after the warm-up pair.
                if trial != 0 {
                    assert_eq!(*counts.get_or_insert((drivers, calls)), (drivers, calls));
                }
                let result = (words, literals);
                if let Some(ref prior) = expected {
                    assert_eq!(prior, &result);
                } else {
                    expected = Some(result);
                }
            }
        }
    }
}
