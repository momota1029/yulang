//! Resident prelude. Count requests in a separate build, outside the timed series.
use std::{
    fs,
    hint::black_box,
    io::{self, BufRead, Write},
    path::Path,
    sync::Arc,
};
use yu_core::effect::nominal::syntax::{Prelude, script::RunTarget};

#[cfg(not(counts))]
#[global_allocator]
static ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;

fn compile(lib: &Prelude, path: &Path, text: Arc<str>, paper: bool) -> (&'static str, usize) {
    if paper {
        let script = lib
            .compile_with_math_literals(text, path, "paper", "site", |_| {})
            .unwrap();
        return ("paper", black_box(&script).control_words());
    }
    let mut result = None;
    lib.run_selected(text, Some(path), true, true, |target| {
        result = Some(match black_box(target) {
            RunTarget::Registers(_) => ("registers", 0),
            RunTarget::Script(script, _) => ("script", script.control_words()),
        });
        Ok(Vec::new())
    })
    .unwrap();
    result.unwrap()
}

fn main() {
    std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(run)
        .unwrap()
        .join()
        .unwrap()
}

fn run() {
    let lib = Prelude::standard().unwrap();
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let mut fields = line.splitn(3, ' ');
        let count: usize = fields.next().unwrap().parse().unwrap();
        let paper = fields.next().unwrap() == "paper";
        let path = Path::new(fields.next().unwrap());
        let text: Arc<str> = fs::read_to_string(path).unwrap().into();
        let mut result = None;
        let start = read();
        for _ in 0..count {
            let current = compile(lib, path, text.clone(), paper);
            assert_eq!(*result.get_or_insert(current), current);
        }
        let end = read();
        let (route, words) = result.unwrap();
        println!("{route} {words} {} {}", end.0 - start.0, end.1 - start.1);
        io::stdout().flush().unwrap();
    }
}

#[cfg(not(counts))]
fn read() -> (u128, u128) {
    use std::{sync::OnceLock, time::Instant};
    static BEGIN: OnceLock<Instant> = OnceLock::new();
    let since = BEGIN.get_or_init(Instant::now);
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

    (cpu(), since.elapsed().as_nanos())
}

#[cfg(counts)]
fn read() -> (usize, usize) {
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
    (CALLS.load(Relaxed), BYTES.load(Relaxed))
}
