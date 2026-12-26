//! Count Rust allocator requests during one execution of resident.rs's Yulang
//! workload. Each realloc contributes its full new size to requested_bytes.
//! These totals exclude compilation and verification and do not measure RSS.
use mimalloc::MiMalloc;
use std::alloc::{GlobalAlloc, Layout};
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
use std::{fs, path::Path};
use yu_core::effect::nominal::syntax::script::{Host, RunInput, RunTarget};

fn main() {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let [input, answer] = args.as_slice() else {
        panic!("expected input CSV and expected output paths")
    };
    let expected = fs::read(answer).unwrap();
    let source = include_str!("table.yu").into();
    let path = Path::new(file!()).with_file_name("table.yu");
    let args = std::slice::from_ref(input);
    RunInput::standard(&source, Some(&path), true, true)
        .unwrap()
        .execute(|target| {
            let mut out = Vec::new();
            ALLOC.store(0, Relaxed);
            REALLOC.store(0, Relaxed);
            BYTES.store(0, Relaxed);
            let engine = match target {
                RunTarget::Registers(program) => {
                    program.run_with_args(&mut out, 131072, Host::Native, args)?;
                    "registers"
                }
                RunTarget::Script(program, _) => {
                    program.run_with_args(&mut out, 131072, Host::Native, args)?;
                    "script"
                }
            };
            let alloc = ALLOC.load(Relaxed);
            let realloc = REALLOC.load(Relaxed);
            let bytes = BYTES.load(Relaxed);
            assert_eq!(out, expected);
            println!(
                r#"{{"engine":"{engine}","allocations":{alloc},"reallocations":{realloc},"requests":{},"requested_bytes":{bytes}}}"#,
                alloc + realloc
            );
            Ok(Vec::new())
        })
        .unwrap();
}

struct Count;
#[global_allocator]
static ALLOCATOR: Count = Count;
static ALLOC: AtomicU64 = AtomicU64::new(0);
static REALLOC: AtomicU64 = AtomicU64::new(0);
static BYTES: AtomicU64 = AtomicU64::new(0);

// SAFETY: each call passes its arguments and result through unchanged.
// The counters are process-wide atomics and do not allocate.
unsafe impl GlobalAlloc for Count {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        ALLOC.fetch_add(1, Relaxed);
        BYTES.fetch_add(layout.size() as u64, Relaxed);
        unsafe { MiMalloc.alloc(layout) }
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        ALLOC.fetch_add(1, Relaxed);
        BYTES.fetch_add(layout.size() as u64, Relaxed);
        unsafe { MiMalloc.alloc_zeroed(layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        REALLOC.fetch_add(1, Relaxed);
        BYTES.fetch_add(size as u64, Relaxed);
        unsafe { MiMalloc.realloc(ptr, layout, size) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        unsafe { MiMalloc.dealloc(ptr, layout) }
    }
}
