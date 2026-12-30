//! Linux diagnostic. Count all executable virtual pages, including the host.
use std::{env, fs, thread};
use yu_core::effect::nominal::syntax::Prelude;

fn executable_kib() -> usize {
    fs::read_to_string("/proc/self/maps")
        .unwrap()
        .lines()
        .filter_map(|line| {
            let mut parts = line.split_whitespace();
            let span = parts.next()?;
            parts.next()?.contains('x').then(|| {
                let (lo, hi) = span.split_once('-').unwrap();
                usize::from_str_radix(hi, 16).unwrap() - usize::from_str_radix(lo, 16).unwrap()
            })
        })
        .sum::<usize>()
        / 1024
}

fn main() {
    let source = fs::read_to_string(env::args_os().nth(1).unwrap()).unwrap();
    assert_eq!(source.matches("32769").count(), 1);
    println!("key\tbuilds\thits\tbody_bytes\texec_kib");
    println!("start\t0\t0\t0\t{}", executable_kib());
    thread::Builder::new()
        .stack_size(16 << 20)
        .spawn(move || {
            let lib = Prelude::standard().unwrap();
            let programs = (0..24)
                .map(|i| {
                    let s = source.replace("32769", &(2200 + i).to_string());
                    lib.compile_cps_program_at(s.into(), None).unwrap()
                })
                .collect::<Vec<_>>();
            println!("ready\t0\t0\t0\t{}", executable_kib());
            for i in (0..24).chain([16, 23, 15]) {
                let (out, r) = programs[i].evaluate_ssa(65536).unwrap();
                let stop = 2200 + i;
                let expected = 3 * (7 + stop * (stop - 1) / 2) + stop;
                assert_eq!(out, format!("{expected}\n").as_bytes());
                assert_eq!((r.ssa_steps, r.ssa_stops), (stop, 1));
                println!(
                    "{i}\t{}\t{}\t{}\t{}",
                    r.ssa_native_builds,
                    r.ssa_native_hits,
                    r.ssa_native_code_bytes,
                    executable_kib()
                );
            }
        })
        .unwrap()
        .join()
        .unwrap();
    println!("joined\t0\t0\t0\t{}", executable_kib());
}
