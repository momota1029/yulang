//! Linux x86-64, glibc, static relocation. Instrumented separately from timing.
use std::{
    alloc::{GlobalAlloc, Layout},
    ffi::{c_int, c_void},
    io::{self, BufRead},
    path::Path,
    sync::{
        Arc,
        atomic::{AtomicUsize, Ordering::Relaxed},
    },
};
use yu_core::effect::nominal::syntax::Prelude;

fn main() {
    std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(measure)
        .unwrap()
        .join()
        .unwrap()
}

fn measure() {
    let mut addresses = std::env::args()
        .skip(1)
        .map(|s| usize::from_str_radix(&s, 16).unwrap());
    let start = addresses.next().unwrap();
    let size = addresses.next().unwrap();
    assert!(start != 0 && size != 0 && addresses.next().is_none());
    let lib = Prelude::standard().unwrap();
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let (mode, path) = line.split_once(' ').unwrap();
        let path = Path::new(path);
        let text: Arc<str> = std::fs::read_to_string(path).unwrap().into();
        let compile = || match mode {
            "paper" => {
                let script = lib
                    .compile_with_math_literals(text.clone(), path, "paper", "site", |_| {})
                    .unwrap();
                std::hint::black_box(script.control_words());
            }
            "cli" => {
                lib.run_selected(text.clone(), Some(path), true, true, |_| Ok(Vec::new()))
                    .unwrap();
            }
            _ => panic!("unknown entry"),
        };
        compile();
        let base = LIVE.load(Relaxed);
        PEAK.store(base, Relaxed);
        CURSORS.store(0, Relaxed);
        REQUESTS.store(0, Relaxed);
        END.store(start + size, Relaxed);
        START.store(start, Relaxed);
        compile();
        START.store(0, Relaxed);
        let cursors = CURSORS.load(Relaxed);
        let requests = REQUESTS.load(Relaxed);
        let extra = PEAK.load(Relaxed) - base;
        assert!(cursors > 0 && cursors <= requests);
        println!("{} {requests} {cursors} {extra}", path.display());
    }
}

static START: AtomicUsize = AtomicUsize::new(0);
static END: AtomicUsize = AtomicUsize::new(0);
static CURSORS: AtomicUsize = AtomicUsize::new(0);
static REQUESTS: AtomicUsize = AtomicUsize::new(0);
static LIVE: AtomicUsize = AtomicUsize::new(0);
static PEAK: AtomicUsize = AtomicUsize::new(0);

unsafe extern "C" {
    fn backtrace(buffer: *mut *mut c_void, size: c_int) -> c_int;
}

#[inline(never)]
fn added(size: usize) {
    let total = LIVE.fetch_add(size, Relaxed).wrapping_add(size);
    let start = START.load(Relaxed);
    if start == 0 {
        return;
    }
    REQUESTS.fetch_add(1, Relaxed);
    PEAK.fetch_max(total, Relaxed);
    if size == 64 {
        // glibc uses its own allocator. No Rust allocation or symbol
        // resolution in this callback. IPs point past the call instruction.
        let mut frames = [std::ptr::null_mut(); 5];
        // SAFETY: the array holds five writable pointers for glibc.
        unsafe { backtrace(frames.as_mut_ptr(), frames.len() as c_int) };
        let end = END.load(Relaxed);
        if frames
            .iter()
            .any(|&ip| start < ip as usize && ip as usize <= end)
        {
            CURSORS.fetch_add(1, Relaxed);
        }
    }
}

struct Trace;

#[global_allocator]
static ALLOCATOR: Trace = Trace;

// SAFETY: forward each request to the same allocator with its original
// pointer, layout and size. A failed realloc leaves the old block live.
unsafe impl GlobalAlloc for Trace {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let result = unsafe { mimalloc::MiMalloc.alloc(layout) };
        if !result.is_null() {
            added(layout.size());
        }
        result
    }
    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        let result = unsafe { mimalloc::MiMalloc.alloc_zeroed(layout) };
        if !result.is_null() {
            added(layout.size());
        }
        result
    }
    unsafe fn dealloc(&self, p: *mut u8, layout: Layout) {
        LIVE.fetch_sub(layout.size(), Relaxed);
        unsafe { mimalloc::MiMalloc.dealloc(p, layout) }
    }
    unsafe fn realloc(&self, p: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        let result = unsafe { mimalloc::MiMalloc.realloc(p, layout, size) };
        if !result.is_null() {
            LIVE.fetch_sub(layout.size(), Relaxed);
            added(size);
        }
        result
    }
}
