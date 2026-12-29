//! Execute the same checked Script for every sample. Compare the command stream outside timing.
use std::{
    env, fs,
    io::{self, BufRead},
    path::PathBuf,
};
use yu_core::effect::nominal::syntax::Prelude;

#[allow(dead_code)]
mod measure;

#[cfg(not(count))]
#[global_allocator]
static ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;

#[cfg(count)]
mod heap {
    include!(env!("ALLOCATOR_RS"));

    pub(super) fn reset() -> usize {
        let initial = LIVE.load(Relaxed);
        PEAK.store(initial, Relaxed);
        for n in [&ALLOCS, &REALLOCS, &BYTES] {
            n.store(0, Relaxed);
        }
        initial
    }

    pub(super) fn stats(initial: usize) -> [usize; 4] {
        [
            ALLOCS.load(Relaxed),
            REALLOCS.load(Relaxed),
            BYTES.load(Relaxed),
            PEAK.load(Relaxed) - initial,
        ]
    }
}

fn main() {
    let mut args = env::args_os().skip(1);
    let source = PathBuf::from(args.next().unwrap());
    let output = PathBuf::from(args.next().unwrap());
    let script = Prelude::standard()
        .unwrap()
        .compile_at(
            fs::read_to_string(&source).unwrap().into(),
            Some(&source),
            false,
        )
        .unwrap();
    let options = if let Some(font) = args.next() {
        // Same two-body-font configuration as math_pdf --flow without
        // mappings, optional script font or extra measured text runs.
        let table = measure::table(&fs::read(font).unwrap(), measure::SYMBOLS, true).unwrap();
        let mut options = vec!["--flow".to_owned(), measure::SYMBOLS.to_owned()];
        options.extend(table.values().map(|v| v.to_string()));
        options
    } else {
        vec!["--html".to_owned()]
    };
    println!("ready");
    for line in io::stdin().lock().lines() {
        line.unwrap();
        let mut commands = Vec::new();
        #[cfg(count)]
        let initial = heap::reset();
        #[cfg(not(count))]
        let start = std::time::Instant::now();
        let result = script
            .run_with_print_options(
                &mut commands,
                65_536,
                &options,
                |name| {
                    fs::read_to_string(source.with_file_name(name))
                        .map(Into::into)
                        .map_err(|e| e.to_string())
                },
                &options,
            )
            .unwrap();
        #[cfg(not(count))]
        let elapsed = start.elapsed().as_nanos();
        #[cfg(count)]
        let [allocs, reallocs, bytes, growth] = heap::stats(initial);
        assert!(!commands.is_empty());
        fs::write(&output, commands).unwrap();
        drop(result);
        #[cfg(not(count))]
        println!("{elapsed}");
        #[cfg(count)]
        println!("{allocs} {reallocs} {bytes} {growth}");
    }
}
