//! Account for the requested bytes still live in a diagnostic build of the LS.
//! Do not include allocator metadata, the server stack or mapped files.
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::Relaxed};

#[global_allocator]
static COUNT: Count = Count;
static LIVE: AtomicUsize = AtomicUsize::new(0);
static PEAK: AtomicUsize = AtomicUsize::new(0);
static SNAPSHOT: AtomicBool = AtomicBool::new(false);

struct Count;

fn add(bytes: usize) {
    PEAK.fetch_max(LIVE.fetch_add(bytes, Relaxed) + bytes, Relaxed);
}

// SAFETY: all arguments and return values are passed through to System.
// A failed realloc retains the old allocation.
unsafe impl GlobalAlloc for Count {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let result = unsafe { System.alloc(layout) };
        if !result.is_null() {
            add(layout.size());
        }
        result
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        let result = unsafe { System.alloc_zeroed(layout) };
        if !result.is_null() {
            add(layout.size());
        }
        result
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        let result = unsafe { System.realloc(ptr, layout, size) };
        if !result.is_null() {
            if size > layout.size() {
                add(size - layout.size());
            } else {
                LIVE.fetch_sub(layout.size() - size, Relaxed);
            }
        }
        result
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        LIVE.fetch_sub(layout.size(), Relaxed);
        unsafe { System.dealloc(ptr, layout) }
    }
}

// lsp.py sends documentSymbol last in every statistics revision.
// Record the total after dropping the reply and before reading another frame.
pub fn after_message(method: &str) {
    SNAPSHOT.store(method == "textDocument/documentSymbol", Relaxed);
}

pub fn before_read() {
    if SNAPSHOT.swap(false, Relaxed) {
        use std::io::Write;
        let live = LIVE.load(Relaxed);
        let peak = PEAK.swap(live, Relaxed);
        // The two processes share a redirected stderr. Send each line
        // in one write, even when they finish consecutive requests together.
        let line = format!("{} {live} {peak}\n", env!("LS_BUILD"));
        std::io::stderr().write_all(line.as_bytes()).unwrap();
    }
}
