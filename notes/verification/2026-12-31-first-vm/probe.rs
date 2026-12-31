//! Linux diagnostic. Keep thread creation and compilation outside the intervals.
use std::{env, fs, path::Path, thread, time::Instant};
use yu_core::effect::nominal::syntax::{Prelude, script::Host};

#[cfg(not(system))]
#[path = "../../../crates/yu-core/native/allocator.rs"]
mod allocator;

fn usage() -> (i64, i64) {
    let mut u = std::mem::MaybeUninit::uninit();
    // SAFETY: the kernel initializes the whole rusage on success.
    unsafe {
        assert_eq!(libc::getrusage(libc::RUSAGE_THREAD, u.as_mut_ptr()), 0);
        let u = u.assume_init();
        (u.ru_minflt, u.ru_nvcsw + u.ru_nivcsw)
    }
}

fn execute(path: &Path, other: &str, worker: &str, i: usize) {
    let lib = Prelude::standard().unwrap();
    let file = path
        .with_file_name(if other == "none" { "tiny" } else { other })
        .with_extension("yu");
    let q = lib
        .compile_cps_program_at(fs::read_to_string(&file).unwrap().into(), Some(&file))
        .unwrap();
    let expected = fs::read(path.with_extension("out")).unwrap();
    let p = lib
        .compile_cps_program_at(fs::read_to_string(path).unwrap().into(), Some(path))
        .unwrap();
    let sample = || {
        let mut output = vec![];
        let (a, b) = usage();
        let now = Instant::now();
        p.run_with_args(&mut output, 65536, Host::Native, &[])
            .unwrap();
        let elapsed = now.elapsed().as_nanos();
        let (x, y) = usage();
        assert_eq!(output, expected);
        (elapsed, x - a, y - b)
    };
    if other != "none" {
        q.run_with_args(&mut vec![], 65536, Host::Native, &[])
            .unwrap();
    }
    let (a, faults, switches) = sample();
    let b = sample().0;
    let c = sample().0;
    let name = path.file_stem().unwrap().to_str().unwrap();
    println!("{worker},{name},{other},{i},{a},{b},{c},{faults},{switches}");
}

fn main() {
    assert_eq!(env::var("YUAMI_CACHE").unwrap(), "off");
    let paths: Vec<_> = env::args()
        .skip(1)
        .map(|p| fs::canonicalize(p).unwrap())
        .collect();
    println!("worker,case,other,i,first,second,third,faults,switches");
    for i in 0..10 {
        for path in &paths {
            let name = path.file_stem().unwrap().to_str().unwrap();
            let mut others = vec!["none", "tiny", "init"];
            if !others.contains(&name) {
                others.push(name);
            }
            for other in others {
                if other == "none" {
                    execute(path, other, "main", i);
                }
                thread::scope(|s| {
                    thread::Builder::new()
                        .stack_size(64 << 20)
                        .spawn_scoped(s, || execute(path, other, "new", i))
                        .unwrap()
                        .join()
                        .unwrap()
                });
            }
        }
    }
}
