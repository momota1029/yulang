//! One fresh, checked document per measured insertion. Use the same
//! driver protocol as ../2026-12-27-manuscript-compile/compile.rs.
use std::{
    fmt::Write,
    io::{self, BufRead},
    sync::Arc,
    time::Instant,
};
use yu_core::effect::nominal::syntax::script::Incremental;

#[cfg(not(count))]
#[global_allocator]
static ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;

#[cfg(count)]
mod heap {
    // link.sh extracts the allocator from the existing allocation probe.
    include!(env!("ALLOCATOR_RS"));

    pub(super) fn start() -> usize {
        #[cfg(largest)]
        LARGEST.store(0, Relaxed);
        let initial = LIVE.load(Relaxed);
        PEAK.store(initial, Relaxed);
        for n in [&ALLOCS, &REALLOCS, &BYTES] {
            n.store(0, Relaxed)
        }
        initial
    }
    pub(super) fn finish(start: usize, words: usize) {
        #[cfg(largest)]
        eprintln!("largest {}", LARGEST.load(Relaxed));
        let get = |v: &AtomicUsize| v.load(Relaxed);
        println!("allocs reallocs requested_bytes peak_growth retained_growth control_words");
        println!(
            "{} {} {} {} {} {words}",
            get(&ALLOCS),
            get(&REALLOCS),
            get(&BYTES),
            get(&PEAK) - start,
            get(&LIVE) as i128 - start as i128
        );
    }
}

fn main() {
    let mut text = String::from("our leaf x = 1\n");
    for i in 0..1023 {
        writeln!(text, "our f{i} x = leaf x").unwrap();
    }
    text.push_str("say (f1022 0)");
    let source: Arc<str> = text.as_str().into();
    let at = text.find("our f512 ").unwrap();
    let insert = "our extra y = false\n";
    text.insert_str(at, insert);
    let output = std::env::args_os().nth(1).unwrap();
    for line in io::stdin().lock().lines() {
        let id = line.unwrap();
        #[cfg(setup_count)]
        let base = heap::start();
        let init = Instant::now();
        let mut session = Incremental::default();
        #[cfg(setup_count)]
        {
            let words = session
                .inspect_script(source.clone())
                .unwrap()
                .0
                .control_words();
            heap::finish(base, words);
        }
        #[cfg(not(setup_count))]
        session.inspect_script(source.clone()).unwrap();
        let setup = init.elapsed().as_nanos();
        #[cfg(all(count, not(setup_count)))]
        let base = heap::start();
        let before = usage();
        let start = Instant::now();
        let (script, types) = session.inspect_edit(at..at, insert).unwrap();
        let wall = start.elapsed().as_nanos();
        let after = usage();
        #[cfg(all(count, not(setup_count)))]
        heap::finish(base, script.control_words());
        let stats = session.stats();
        assert!(session.matches_source(&text) && stats.reused_syntax);
        assert_eq!(
            (stats.solved, stats.reused, stats.shared_declarations),
            (1, 1024, 1024)
        );
        let mut bytes = vec![];
        let values = script.run(&mut bytes, 1024).unwrap();
        assert_eq!(bytes, b"1\n");
        let report = format!(
            "{} {} {}\n{stats:?}\n{types:?}\n{values:?}\n{bytes:?}",
            source.len(),
            at,
            script.control_words()
        );
        std::fs::write(&output, report).unwrap();
        drop((script, session));
        println!(
            "{id} {wall} {} {} {setup}",
            after.0 - before.0,
            after.1 - before.1
        );
    }
}
fn usage() -> (i64, i64) {
    let mut r = std::mem::MaybeUninit::<libc::rusage>::uninit();
    // SAFETY: on success getrusage initializes the entire structure.
    let usage = unsafe {
        assert_eq!(libc::getrusage(libc::RUSAGE_SELF, r.as_mut_ptr()), 0);
        r.assume_init()
    };
    let ns = |t: libc::timeval| t.tv_sec * 1_000_000_000 + t.tv_usec * 1000;
    (ns(usage.ru_utime), ns(usage.ru_stime))
}
