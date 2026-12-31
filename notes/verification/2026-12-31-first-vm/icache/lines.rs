//! Linux x86-64. Read one byte per selected line of this executable's own text.
use std::{env, fs, path::Path, thread, time::Instant};
use yu_core::effect::nominal::syntax::{Prelude, script::Host};

#[global_allocator]
static ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;

fn image() -> (usize, usize) {
    let exe = env::current_exe().unwrap();
    let maps = fs::read_to_string("/proc/self/maps").unwrap();
    let mut ranges = maps.lines().filter_map(|line| {
        let mut fields = line.split_whitespace();
        let bounds = fields.next()?;
        if fields.next()? != "r-xp" || !line.ends_with(exe.to_str().unwrap()) {
            return None;
        }
        let (x, y) = bounds.split_once('-')?;
        Some((
            usize::from_str_radix(x, 16).unwrap(),
            usize::from_str_radix(y, 16).unwrap(),
        ))
    });
    let (base, end) = ranges.next().unwrap();
    assert!(ranges.next().is_none() && (base..end).contains(&(main as *const () as usize)));
    (base, end)
}

fn sample(path: &Path, lines: &[usize], mode: &str, arm: &str, pass: usize) {
    let source = fs::read_to_string(path).unwrap();
    let expected = fs::read(path.with_extension("out")).unwrap();
    let p = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(source.into(), Some(path))
        .unwrap();
    let mut out = vec![];
    let start = Instant::now();
    for &address in lines {
        // SAFETY: each address was checked against the persistent read/execute
        // mapping of this binary. No unload or mapping changes occur.
        unsafe {
            std::ptr::read_volatile(address as *const u8);
        }
    }
    let timer = Instant::now();
    p.run_with_args(&mut out, 65536, Host::Native, &[]).unwrap();
    let end = Instant::now();
    assert_eq!(out, expected);
    if mode != "trace" {
        println!(
            "{},{pass},{arm},{},{}",
            path.file_stem().unwrap().to_str().unwrap(),
            (timer - start).as_nanos(),
            (end - timer).as_nanos()
        );
    }
}

fn main() {
    assert_eq!(env::var("YUAMI_CACHE").unwrap(), "off");
    let (base, end) = image();
    let mode = env::args().nth(1).unwrap();
    let paths = env::args()
        .skip(2)
        .map(|p| fs::canonicalize(p).unwrap())
        .collect::<Vec<_>>();
    if mode == "trace" {
        println!("{base} {end}");
        for path in paths {
            sample(&path, &[], &mode, "none", 0);
        }
        return;
    }
    assert!(matches!(mode.as_str(), "main" | "new"));
    let arms = ["none", "remote", "page", "trace"];
    println!("case,pass,arm,read_ns,run_ns");
    let order = [0, 1, 3, 2];
    for path in paths {
        let lines = arms.map(|name| {
            if name == "none" {
                return vec![];
            }
            let input = format!("{}.{name}", path.file_stem().unwrap().to_str().unwrap());
            fs::read_to_string(input)
                .unwrap()
                .split_whitespace()
                .map(|s| {
                    let offset: usize = s.parse().unwrap();
                    assert!(offset < end - base && offset.is_multiple_of(64));
                    base + offset
                })
                .collect::<Vec<_>>()
        });
        assert!(!lines[1].is_empty() && lines[1..].iter().all(|l| l.len() == lines[1].len()));
        for pass in 0..=12 {
            for j in order {
                let idx = (j + pass) % 4;
                let exec = || sample(&path, &lines[idx], &mode, arms[idx], pass);
                if mode == "main" {
                    exec();
                } else {
                    thread::scope(|s| {
                        thread::Builder::new()
                            .stack_size(64 << 20)
                            .spawn_scoped(s, exec)
                            .unwrap()
                            .join()
                            .unwrap()
                    });
                }
            }
        }
    }
}
