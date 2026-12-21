use std::{path::PathBuf, sync::Arc, time::Instant};
#[global_allocator]
static ALLOC: mimalloc::MiMalloc = mimalloc::MiMalloc;
// Linux x86_64, CLOCK_THREAD_CPUTIME_ID.
#[repr(C)]
struct Timespec {
    tv_sec: i64,
    tv_nsec: i64,
}
unsafe extern "C" {
    fn clock_gettime(clock: i32, t: *mut Timespec) -> i32;
}
fn cpu() -> u64 {
    let mut ts = Timespec {
        tv_sec: 0,
        tv_nsec: 0,
    };
    assert_eq!(unsafe { clock_gettime(3, &mut ts) }, 0);
    ts.tv_sec as u64 * 1_000_000_000 + ts.tv_nsec as u64
}
type Input = (PathBuf, Arc<str>);
fn read(p: &str) -> Input {
    (p.into(), std::fs::read_to_string(p).unwrap().into())
}
macro_rules! runner {
    ($lib:ident,$inputs:expr) => {{
        let (mut wall, mut dur, mut words) = (0, 0, 0);
        for (path, src) in $inputs {
            let text = src.clone();
            let start = Instant::now();
            let t = cpu();
            $lib.run_entry(text, Some(path), true, |s, _| {
                dur += cpu() - t;
                wall += start.elapsed().as_nanos();
                words += s.control_words();
                Ok(vec![])
            })
            .unwrap();
        }
        (dur, wall, words)
    }};
}
fn run() {
    let base = base::effect::nominal::syntax::Prelude::standard().unwrap();
    let prev = prev::effect::nominal::syntax::Prelude::standard().unwrap();
    let next = next::effect::nominal::syntax::Prelude::standard().unwrap();
    let small: Vec<_> = std::env::args().skip(1).map(|p| read(&p)).collect();
    assert_eq!(small.len(), 14);
    let orders = [
        [0, 1, 2],
        [1, 2, 0],
        [2, 0, 1],
        [2, 1, 0],
        [1, 0, 2],
        [0, 2, 1],
    ];
    println!(
        "input\tbytes\tpair\torder\tbase_cpu\tprev_cpu\tnext_cpu\tbase_wall\tprev_wall\tnext_wall"
    );
    for (name, inputs) in [
        ("ordinary", small),
        ("example21", vec![read("examples/21_streaming_fit.yu")]),
        ("example22", vec![read("examples/22_variable_fit.yu")]),
        ("article", vec![read("examples/yumark_article/main.yu")]),
    ] {
        let bytes: usize = inputs.iter().map(|(_, t)| t.len()).sum();
        for (pair, [x, y, z]) in orders.into_iter().enumerate() {
            let mut runs = [(0, 0, 0); 3];
            // Give each revision one turn in each position per sample.
            for order in [[x, y, z], [y, z, x], [z, x, y]] {
                for i in order {
                    let (cpu, wall, words) = match i {
                        0 => runner!(base, &inputs),
                        1 => runner!(prev, &inputs),
                        _ => runner!(next, &inputs),
                    };
                    let (c, w, n) = &mut runs[i];
                    *c += cpu;
                    *w += wall;
                    *n += words;
                }
            }
            for (cpu, wall, _) in &mut runs {
                *cpu /= 3;
                *wall /= 3;
            }
            let [(a, t, w), (b, u, k), (c, v, l)] = runs;
            assert_eq!((w, k), (k, l));
            if pair > 0 {
                println!("{name}\t{bytes}\t{pair}\t{x}{y}{z}\t{a}\t{b}\t{c}\t{t}\t{u}\t{v}");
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
