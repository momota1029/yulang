use std::{env, path::PathBuf, sync::Arc};
use yu_core::effect::nominal::syntax::Prelude;
#[cfg(timed)]
use yu_core::template_clock;

fn main() {
    let files: Vec<_> = env::args_os()
        .skip(1)
        .map(|name| {
            let p = PathBuf::from(name);
            let s: Arc<str> = std::fs::read_to_string(&p).unwrap().into();
            (p, s)
        })
        .collect();
    let first: usize = env::var("YUAMI_TEMPLATE_RUN").map_or(0, |v| v.parse().unwrap());
    for run in first..first + if cfg!(timed) && first == 0 { 4 } else { 1 } {
        let lib = Prelude::standard().unwrap();
        for pass in 1..=2 {
            for (case, (file, text)) in files.iter().enumerate() {
                #[cfg(timed)]
                {
                    template_clock::clear();
                    println!("CASE {run} {pass} {case}");
                }
                #[cfg(not(timed))]
                eprintln!("CASE {run} {pass} {case}");
                let result = lib.check_at(text.clone(), Some(file), false);
                assert!(result.is_ok(), "{file:?} {result:?}");
                #[cfg(timed)]
                template_clock::report();
                #[cfg(not(timed))]
                eprintln!("DONE");
            }
        }
    }
}
