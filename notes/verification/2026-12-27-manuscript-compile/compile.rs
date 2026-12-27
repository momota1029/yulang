//! Repeat the compile step of math_pdf --flow, excluding PDF and font work.
use std::collections::BTreeSet;
use std::fmt::Write;
use std::io::{self, BufRead};
use std::path::PathBuf;
use std::time::Instant;
use std::{env, fs, sync::Arc};
use yu_core::effect::nominal::syntax::Prelude;

#[global_allocator]
static ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;

fn main() {
    let mut args = env::args_os().skip(1);
    let source = PathBuf::from(args.next().unwrap());
    let output = PathBuf::from(args.next().unwrap());
    let text: Arc<str> = fs::read_to_string(&source).unwrap().into();
    let lib = Prelude::standard().unwrap();
    for line in io::stdin().lock().lines() {
        let id = line.unwrap();
        let mut literals = BTreeSet::new();
        #[cfg(cpu)]
        let before = usage();
        let start = Instant::now();
        let script = lib
            .compile_with_math_literals(text.clone(), &source, "paper", "site", |s| {
                literals.insert(s.to_owned());
            })
            .unwrap();
        let elapsed = start.elapsed().as_nanos();
        #[cfg(cpu)]
        let after = usage();

        // Compare observable compiler output outside the measured interval.
        let mut report = format!(
            "{}\n{:?}\n{literals:?}\n",
            script.control_words(),
            script.warnings()
        );
        for (name, scheme) in script.schemes() {
            writeln!(report, "{name}: {scheme}").unwrap();
        }
        let mut commands = report.into_bytes();
        let options = ["--html".to_owned()];
        let start = commands.len();
        script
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
        assert!(commands.len() > start);
        fs::write(&output, commands).unwrap();
        drop(script);
        #[cfg(not(cpu))]
        println!("{id} {elapsed}");
        #[cfg(cpu)]
        println!(
            "{id} {elapsed} {} {}",
            after.0 - before.0,
            after.1 - before.1
        );
    }
}

#[cfg(cpu)]
fn usage() -> (i64, i64) {
    let mut out = std::mem::MaybeUninit::<libc::rusage>::uninit();
    // SAFETY: getrusage writes a full rusage to this live, aligned output
    // on success. No field is read if the call fails.
    let data = unsafe {
        assert_eq!(libc::getrusage(libc::RUSAGE_SELF, out.as_mut_ptr()), 0);
        out.assume_init()
    };
    let ns = |t: libc::timeval| t.tv_sec * 1_000_000_000 + t.tv_usec * 1_000;
    (ns(data.ru_utime), ns(data.ru_stime))
}
