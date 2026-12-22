//! A persistent standard prelude, with a fresh run_selected for every
//! input. Stop at the host boundary. No VM or register code is executed.
use std::{fs, hint::black_box, path::Path, sync::Arc};
use yu_core::effect::nominal::syntax::{Prelude, script::RunTarget};

#[cfg(not(counts))]
#[global_allocator]
static ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;

fn prepare(lib: &Prelude, path: &Path, text: &Arc<str>, boundary: impl FnOnce(bool)) {
    lib.run_selected(text.clone(), Some(path), true, true, |target| {
        boundary(matches!(black_box(target), RunTarget::Registers(_)));
        Ok(Vec::new())
    })
    .unwrap();
}

#[cfg(not(counts))]
fn main() {
    use std::io::{self, BufRead, Write};
    use std::time::Instant;
    #[cfg(not(all(
        target_os = "linux",
        target_arch = "x86_64",
        target_pointer_width = "64"
    )))]
    compile_error!("This probe uses the Linux x86-64 timespec ABI");

    #[repr(C)]
    struct Timespec {
        seconds: i64,
        nanos: i64,
    }

    unsafe extern "C" {
        fn clock_gettime(clock: i32, time: *mut Timespec) -> i32;
    }

    fn cpu() -> u128 {
        const THREAD_CPU: i32 = 3;
        let mut t = Timespec {
            seconds: 0,
            nanos: 0,
        };
        // SAFETY: t is a writable timespec for this Linux x86-64 target.
        assert_eq!(unsafe { clock_gettime(THREAD_CPU, &mut t) }, 0);
        t.seconds as u128 * 1_000_000_000 + t.nanos as u128
    }

    let lib = Prelude::standard().unwrap();
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let (count, file) = line.split_once(' ').unwrap();
        let path = Path::new(file);
        let text: Arc<str> = fs::read_to_string(path).unwrap().into();
        let mut registers = false;
        let (mut phase, mut total, mut elapsed) = (0, 0, 0);
        for _ in 0..count.parse::<usize>().unwrap() {
            let start = cpu();
            let now = Instant::now();
            prepare(lib, path, &text, |selected| {
                phase += cpu() - start;
                registers = selected;
            });
            total += cpu() - start;
            elapsed += now.elapsed().as_nanos();
        }
        println!("{registers} {phase} {total} {elapsed}");
        io::stdout().flush().unwrap();
    }
}

#[cfg(counts)]
fn main() {
    use std::alloc::{GlobalAlloc, Layout};
    use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
    struct Counting;

    static CALLS: AtomicUsize = AtomicUsize::new(0);
    static BYTES: AtomicUsize = AtomicUsize::new(0);
    fn add(n: usize) {
        CALLS.fetch_add(1, Relaxed);
        BYTES.fetch_add(n, Relaxed);
    }

    // SAFETY: the wrapper passes layout, pointer and size through unchanged
    // and uses the same allocator for each matching deallocation.
    unsafe impl GlobalAlloc for Counting {
        unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
            add(layout.size());
            unsafe { mimalloc::MiMalloc.alloc(layout) }
        }
        unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
            add(layout.size());
            unsafe { mimalloc::MiMalloc.alloc_zeroed(layout) }
        }
        unsafe fn dealloc(&self, p: *mut u8, layout: Layout) {
            unsafe { mimalloc::MiMalloc.dealloc(p, layout) }
        }
        unsafe fn realloc(&self, p: *mut u8, layout: Layout, size: usize) -> *mut u8 {
            add(size);
            unsafe { mimalloc::MiMalloc.realloc(p, layout, size) }
        }
    }
    #[global_allocator]
    static ALLOCATOR: Counting = Counting;
    let lib = Prelude::standard().unwrap();
    for file in std::env::args().skip(1) {
        let path = Path::new(&file);
        let text: Arc<str> = fs::read_to_string(path).unwrap().into();
        let run = || {
            let mut registers = false;
            CALLS.store(0, Relaxed);
            BYTES.store(0, Relaxed);
            prepare(lib, path, &text, |selected| registers = selected);
            (registers, CALLS.load(Relaxed), BYTES.load(Relaxed))
        };
        println!("{file} {:?} {:?}", run(), run());
    }
}
