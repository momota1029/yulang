use mimalloc::MiMalloc;
use std::{path::PathBuf, sync::Arc};

#[cfg(not(counts))]
#[global_allocator]
static ALLOC: MiMalloc = MiMalloc;

#[cfg(counts)]
mod alloc {
    use super::*;
    use std::alloc::{GlobalAlloc, Layout};
    use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
    static N: AtomicUsize = AtomicUsize::new(0);
    pub fn now() -> usize {
        N.load(Relaxed)
    }
    struct Count;
    #[global_allocator]
    static ALLOC: Count = Count;
    unsafe impl GlobalAlloc for Count {
        unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
            N.fetch_add(1, Relaxed);
            unsafe { MiMalloc.alloc(layout) }
        }
        unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
            N.fetch_add(1, Relaxed);
            unsafe { MiMalloc.alloc_zeroed(layout) }
        }
        unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
            unsafe { MiMalloc.dealloc(ptr, layout) }
        }
        unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, size: usize) -> *mut u8 {
            N.fetch_add(1, Relaxed);
            unsafe { MiMalloc.realloc(ptr, layout, size) }
        }
    }
}

type Input = (PathBuf, Arc<str>);
fn read(path: &str) -> Input {
    (path.into(), std::fs::read_to_string(path).unwrap().into())
}

macro_rules! runner {
    ($lib:ident, $inputs:expr, $execute:expr) => {{
        let mut cost = 0u128;
        let mut checks = Vec::new();
        for (path, source) in $inputs {
            let mut out = Vec::new();
            let mut words = 0;
            #[cfg(counts)]
            let start = alloc::now();
            #[cfg(not(counts))]
            let start = std::time::Instant::now();
            let roots = $lib
                .run_entry(source.clone(), Some(path), true, |script, _| {
                    #[cfg(counts)]
                    {
                        cost += (alloc::now() - start) as u128;
                    }
                    #[cfg(not(counts))]
                    {
                        cost += start.elapsed().as_nanos();
                    }
                    words = script.control_words();
                    if $execute {
                        script.run(&mut out, 65536)
                    } else {
                        Ok(vec![])
                    }
                })
                .unwrap_or_else(|e| panic!("{} {e:?}", path.display()));
            checks.push((words, out, roots));
        }
        (cost, checks)
    }};
}
fn run() {
    let old = old::effect::nominal::syntax::Prelude::standard().unwrap();
    let new = new::effect::nominal::syntax::Prelude::standard().unwrap();
    if let Ok(list) = std::env::var("CORPUS") {
        let mut ok = 0;
        let mut errors = 0;
        for file in std::fs::read_to_string(list).unwrap().lines() {
            let (path, text) = read(file);
            let before = old
                .inspect_at(text.clone(), Some(&path))
                .map(|(s, ty)| (s.control_words(), ty))
                .map_err(|e| format!("{e:?}"));
            let after = new
                .inspect_at(text, Some(&path))
                .map(|(s, ty)| (s.control_words(), ty))
                .map_err(|e| format!("{e:?}"));
            assert_eq!(before, after, "{file}");
            if before.is_ok() { ok += 1 } else { errors += 1 }
        }
        eprintln!("matched {ok} successes, {errors} diagnostics");
        return;
    }
    let small: Vec<_> = std::env::args().skip(1).map(|p| read(&p)).collect();
    assert_eq!(small.len(), 14);
    let mut infix =
        String::from("struct counter {value:int} with:\n    our c.add n = c.value - n\n");
    let mut defaults = String::new();
    for i in 0..256 {
        infix.push_str(&format!("our twice{i} x = x + x\n"));
        defaults.push_str(&format!("our choose{i}({{x = 1, y = 2}}) = (x,y)\n"));
    }
    infix.push_str("twice0 4\n(counter {value:9}) + 2\n");
    defaults.push_str("choose0 {}\nchoose255 {x:3,y:4}\n");
    println!("input\tbytes\tpair\told\tnew");
    for (name, inputs) in [
        ("ordinary", small),
        ("example21", vec![read("examples/21_streaming_fit.yu")]),
        ("example22", vec![read("examples/22_variable_fit.yu")]),
        ("article", vec![read("examples/yumark_article/main.yu")]),
        ("infix", vec![("infix.yu".into(), infix.into())]),
        ("defaults", vec![("defaults.yu".into(), defaults.into())]),
    ] {
        let bytes: usize = inputs.iter().map(|(_, t)| t.len()).sum();
        for pair in 0..=if cfg!(counts) { 1 } else { 3 } {
            let execute = cfg!(counts) && pair == 0 && name != "article";
            let before = || runner!(old, &inputs, execute);
            let after = || runner!(new, &inputs, execute);
            let (a, b) = if pair == 2 {
                let b = after();
                (before(), b)
            } else {
                (before(), after())
            };
            assert_eq!(a.1, b.1, "{name}");
            if pair > 0 {
                println!("{name}\t{bytes}\t{pair}\t{}\t{}", a.0, b.0);
            }
        }
    }
}
fn main() {
    std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(run)
        .unwrap()
        .join()
        .unwrap();
}
