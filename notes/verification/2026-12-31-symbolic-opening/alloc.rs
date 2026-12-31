//! Count allocation requests during one successful check per input.
//! Do not link this allocator into the timing workers.
use std::{
    alloc::{GlobalAlloc, Layout},
    env, fs,
    path::PathBuf,
    sync::{
        Arc,
        atomic::{AtomicU64, Ordering::Relaxed},
    },
};
use yu_core::effect::nominal::syntax::Prelude;

struct Counting;
#[global_allocator]
static ALLOCATOR: Counting = Counting;
static REQUESTS: AtomicU64 = AtomicU64::new(0);
static BYTES: AtomicU64 = AtomicU64::new(0);

fn record(size: usize) {
    REQUESTS.fetch_add(1, Relaxed);
    BYTES.fetch_add(size as u64, Relaxed);
}

// SAFETY: Delegate every request, unchanged, to the same MiMalloc
// allocator. The counters never allocate or unwind.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        record(layout.size());
        unsafe { mimalloc::MiMalloc.alloc(layout) }
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        record(layout.size());
        unsafe { mimalloc::MiMalloc.alloc_zeroed(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        unsafe { mimalloc::MiMalloc.dealloc(ptr, layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        record(size);
        unsafe { mimalloc::MiMalloc.realloc(ptr, layout, size) }
    }
}

fn main() {
    let lib = Prelude::standard().unwrap();
    println!("case,stage,events,units");
    for file in env::args_os().skip(1).map(PathBuf::from) {
        let src: Arc<str> = fs::read_to_string(&file).unwrap().into();
        REQUESTS.store(0, Relaxed);
        BYTES.store(0, Relaxed);
        drop(lib.check_at(src, Some(&file), false).unwrap());
        let count = REQUESTS.load(Relaxed);
        let bytes = BYTES.load(Relaxed);
        let name = file.file_stem().unwrap().to_str().unwrap();
        println!("{name},alloc,{count},{bytes}");
    }
}
