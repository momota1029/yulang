//! Count successful Rust allocation requests. Don't use this build for timing.
use std::alloc::{GlobalAlloc, Layout};
use std::collections::BTreeSet;
use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::{env, fs, sync::Arc};
use yu_core::effect::nominal::syntax::Prelude;

#[global_allocator]
static ALLOCATOR: Count = Count;
struct Count;

static LIVE: AtomicUsize = AtomicUsize::new(0);
static PEAK: AtomicUsize = AtomicUsize::new(0);
static ALLOCS: AtomicUsize = AtomicUsize::new(0);
static REALLOCS: AtomicUsize = AtomicUsize::new(0);
static BYTES: AtomicUsize = AtomicUsize::new(0);

fn record(ptr: *mut u8, old: usize, new: usize) -> *mut u8 {
    if !ptr.is_null() {
        let counter = if old == 0 { &ALLOCS } else { &REALLOCS };
        counter.fetch_add(1, Relaxed);
        BYTES.fetch_add(new, Relaxed);
        let change = new.wrapping_sub(old);
        let live = LIVE.fetch_add(change, Relaxed).wrapping_add(change);
        PEAK.fetch_max(live, Relaxed);
    }
    ptr
}

// SAFETY: the allocator forwards each operation unchanged to MiMalloc.
// Accounting uses only atomics and never reads the allocated storage.
unsafe impl GlobalAlloc for Count {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        record(
            unsafe { mimalloc::MiMalloc.alloc(layout) },
            0,
            layout.size(),
        )
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        record(
            unsafe { mimalloc::MiMalloc.alloc_zeroed(layout) },
            0,
            layout.size(),
        )
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        record(
            unsafe { mimalloc::MiMalloc.realloc(ptr, layout, size) },
            layout.size(),
            size,
        )
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        LIVE.fetch_sub(layout.size(), Relaxed);
        unsafe { mimalloc::MiMalloc.dealloc(ptr, layout) };
    }
}

fn main() {
    let source = PathBuf::from(env::args_os().nth(1).unwrap());
    let text: Arc<str> = fs::read_to_string(&source).unwrap().into();
    let lib = Prelude::standard().unwrap();
    let mut literals = BTreeSet::new();
    let initial = LIVE.load(Relaxed);
    PEAK.store(initial, Relaxed);
    ALLOCS.store(0, Relaxed);
    REALLOCS.store(0, Relaxed);
    BYTES.store(0, Relaxed);
    let script = lib
        .compile_with_math_literals(text.clone(), &source, "paper", "site", |s| {
            literals.insert(s.to_owned());
        })
        .unwrap();
    let allocs = ALLOCS.load(Relaxed);
    let reallocs = REALLOCS.load(Relaxed);
    let bytes = BYTES.load(Relaxed);
    let peak = PEAK.load(Relaxed) - initial;
    let retained = LIVE.load(Relaxed) - initial;
    println!("allocs reallocs requested_bytes peak_growth retained_growth control_words");
    println!(
        "{allocs} {reallocs} {bytes} {peak} {retained} {}",
        script.control_words()
    );
}
