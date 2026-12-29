//! Count the requested sizes of successful allocations during compilation.
use std::alloc::{GlobalAlloc, Layout};
use std::collections::BTreeSet;
use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::{env, fs, sync::Arc};
use yu_core::effect::nominal::syntax::Prelude;

#[cfg(cursors)]
mod cursor;

#[global_allocator]
static ALLOCATOR: Sizes = Sizes;
struct Sizes;
const LIMIT: usize = 64;
static REQUESTS: [AtomicUsize; LIMIT + 2] = [const { AtomicUsize::new(0) }; LIMIT + 2];

fn record(ptr: *mut u8, size: usize) -> *mut u8 {
    if !ptr.is_null() {
        #[cfg(cursors)]
        if size == 64 {
            cursor::record();
        }
        REQUESTS[size.min(LIMIT + 1)].fetch_add(1, Relaxed);
    }
    ptr
}

// SAFETY: all operations are forwarded to MiMalloc unchanged. Recording a
// request never reads ptr. The optional glibc tracer uses a stack buffer
// and does not call back into the Rust allocator.
unsafe impl GlobalAlloc for Sizes {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        record(unsafe { mimalloc::MiMalloc.alloc(layout) }, layout.size())
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        record(
            unsafe { mimalloc::MiMalloc.alloc_zeroed(layout) },
            layout.size(),
        )
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        record(
            unsafe { mimalloc::MiMalloc.realloc(ptr, layout, size) },
            size,
        )
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        unsafe { mimalloc::MiMalloc.dealloc(ptr, layout) };
    }
}

fn main() {
    let source = PathBuf::from(env::args_os().nth(1).unwrap());
    let text: Arc<str> = fs::read_to_string(&source).unwrap().into();
    let lib = Prelude::standard().unwrap();
    let mut literals = BTreeSet::new();
    #[cfg(cursors)]
    cursor::begin();
    for counter in &REQUESTS {
        counter.store(0, Relaxed);
    }
    let script = lib
        .compile_with_math_literals(text.clone(), &source, "paper", "site", |s| {
            literals.insert(s.to_owned());
        })
        .unwrap();
    let counts = REQUESTS.each_ref().map(|counter| counter.load(Relaxed));
    #[cfg(cursors)]
    cursor::finish(counts[64]);
    assert!(script.control_words() > 0);
    for (size, count) in counts.iter().enumerate().take(LIMIT + 1).skip(1) {
        println!("{size} {count}");
    }
    println!("{}+ {}", LIMIT + 1, counts[LIMIT + 1]);
}
