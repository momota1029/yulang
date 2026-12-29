//! Count requests made through the Rust allocator during each run.
//! No output conversion beyond the program's own output is measured.
use std::{
    alloc::{GlobalAlloc, Layout, System},
    fs,
    path::PathBuf,
    sync::{
        Arc,
        atomic::{AtomicUsize, Ordering::Relaxed},
    },
};
use yu_core::effect::nominal::syntax::script::{RunInput, RunTarget};

struct Counting;
#[global_allocator]
static A: Counting = Counting;
static CALLS: AtomicUsize = AtomicUsize::new(0);
static BYTES: AtomicUsize = AtomicUsize::new(0);

fn record(p: *mut u8, n: usize) -> *mut u8 {
    if !p.is_null() {
        CALLS.fetch_add(1, Relaxed);
        BYTES.fetch_add(n, Relaxed);
    }
    p
}

// SAFETY: all arguments pass unchanged to System. The counters use
// no allocation and never access the returned storage.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        record(unsafe { System.alloc(layout) }, layout.size())
    }
    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        record(unsafe { System.alloc_zeroed(layout) }, layout.size())
    }
    unsafe fn realloc(&self, p: *mut u8, layout: Layout, n: usize) -> *mut u8 {
        record(unsafe { System.realloc(p, layout, n) }, n)
    }
    unsafe fn dealloc(&self, p: *mut u8, layout: Layout) {
        unsafe { System.dealloc(p, layout) };
    }
}

fn main() {
    println!("input\trequests\tbytes");
    for path in std::env::args_os().skip(1).map(PathBuf::from) {
        let source: Arc<str> = fs::read_to_string(&path).unwrap().into();
        let answer = fs::read(path.with_extension("out")).unwrap();
        RunInput::standard(&source, Some(&path), true, true)
            .unwrap()
            .execute(|target| {
                let RunTarget::Registers(p) = target else {
                    panic!("expected registers")
                };
                assert_eq!(p.run(65_536).unwrap(), answer);
                CALLS.store(0, Relaxed);
                BYTES.store(0, Relaxed);
                let result = p.run(65_536).unwrap();
                let count = CALLS.load(Relaxed);
                let size = BYTES.load(Relaxed);
                assert_eq!(result, answer);
                println!(
                    "{}\t{count}\t{size}",
                    path.file_stem().unwrap().to_str().unwrap()
                );
                Ok(Vec::new())
            })
            .unwrap();
    }
}
