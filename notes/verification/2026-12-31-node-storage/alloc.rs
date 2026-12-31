//! Rust heap requests for one warm VM run per deterministic .yu file.
//! Link with 2026-12-29-word-counts/link.sh. Run without concurrent
//! workloads in this process. Allocator metadata, mappings and stack
//! space are outside the counters. Do not use this binary for timing.
use std::{
    alloc::{GlobalAlloc, Layout, System},
    env, fs,
    path::PathBuf,
    sync::atomic::{AtomicIsize, AtomicUsize, Ordering::Relaxed},
};
use yu_core::effect::nominal::syntax::script::{RunInput, RunTarget};

#[global_allocator]
static ALLOCATOR: Counting = Counting;
struct Counting;

static REQUESTS: AtomicUsize = AtomicUsize::new(0);
static REALLOCS: AtomicUsize = AtomicUsize::new(0);
static BYTES: AtomicUsize = AtomicUsize::new(0);
// Deltas can be negative if a run releases an older cached allocation.
static LIVE: AtomicIsize = AtomicIsize::new(0);
static PEAK: AtomicIsize = AtomicIsize::new(0);

fn record(p: *mut u8, old: usize, new: usize) -> *mut u8 {
    if !p.is_null() {
        REQUESTS.fetch_add(1, Relaxed);
        BYTES.fetch_add(new, Relaxed);
        // A successful realloc requests its full new size, but only
        // changes live bytes by the difference, even if it moved.
        if old != 0 {
            REALLOCS.fetch_add(1, Relaxed);
        }
        let delta = (new as isize).wrapping_sub(old as isize);
        let before = LIVE.fetch_add(delta, Relaxed);
        PEAK.fetch_max(before.wrapping_add(delta), Relaxed);
    }
    p
}

// SAFETY: forward every argument and result unchanged. No counter
// operation allocates, unwinds, or accesses the underlying storage.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        record(unsafe { System.alloc(layout) }, 0, layout.size())
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        record(unsafe { System.alloc_zeroed(layout) }, 0, layout.size())
    }

    unsafe fn realloc(&self, p: *mut u8, layout: Layout, n: usize) -> *mut u8 {
        record(unsafe { System.realloc(p, layout, n) }, layout.size(), n)
    }

    unsafe fn dealloc(&self, p: *mut u8, layout: Layout) {
        LIVE.fetch_sub(layout.size() as isize, Relaxed);
        unsafe { System.dealloc(p, layout) };
    }
}

fn main() {
    const DEPTH: usize = 65_536;
    println!("case\trequests\treallocs\tbytes\tpeak\tlive\tafter_drop\tresult");
    for path in env::args_os().skip(1).map(PathBuf::from) {
        let name = path.file_stem().unwrap().to_str().unwrap();
        let source = fs::read_to_string(&path).unwrap().into();
        RunInput::standard(&source, Some(&path), true, true)
            .unwrap()
            .execute(|target| {
                let RunTarget::Registers(p) = target else {
                    panic!("{name} did not select the register VM");
                };
                let expected = p.observe(DEPTH).unwrap().0;
                for _ in 0..16 {
                    assert_eq!(p.run(DEPTH).unwrap(), expected, "{name}");
                }

                REQUESTS.store(0, Relaxed);
                REALLOCS.store(0, Relaxed);
                BYTES.store(0, Relaxed);
                LIVE.store(0, Relaxed);
                PEAK.store(0, Relaxed);
                let output = p.run(DEPTH).unwrap();
                let requests = REQUESTS.load(Relaxed);
                let reallocs = REALLOCS.load(Relaxed);
                let bytes = BYTES.load(Relaxed);
                let peak = PEAK.load(Relaxed);
                let live = LIVE.load(Relaxed);

                // No conversion or printing before the last snapshot.
                assert_eq!(output, expected, "{name}");
                let capacity = output.capacity();
                drop(output);
                let after = LIVE.load(Relaxed);
                assert_eq!(live - after, capacity as isize, "{name}");
                let text = std::str::from_utf8(&expected).unwrap();
                println!(
                    "{name}\t{requests}\t{reallocs}\t{bytes}\t{peak}\t{live}\t{after}\t{text:?}"
                );
                Ok(Vec::new())
            })
            .unwrap();
    }
}
