//! Diagnose the first request for 4,096 pairs on a fresh thread. The
//! pre-touch variant is a control, never used in the speed comparison.
use std::{fs, hint::black_box, path::Path, thread, time::Instant};
use yu_core::effect::nominal::syntax::{Prelude, script::Host};

#[path = "../../../crates/yu-core/native/allocator.rs"]
mod allocator;

fn main() {
    println!("sample,case,pre,reserve_ns,touch_ns,write_ns,run_ns");
    for sample in 0..7 {
        for (i, name) in ["linear", "produce", "scan"].into_iter().enumerate() {
            for j in 0..2 {
                thread::Builder::new()
                    .stack_size(64 << 20)
                    .spawn(move || run(sample, name, (i + j + sample) % 2))
                    .unwrap()
                    .join()
                    .unwrap();
            }
        }
    }
}

fn run(sample: usize, name: &str, pre: usize) {
    let path = Path::new(name).with_extension("yu").canonicalize().unwrap();
    let p = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(fs::read_to_string(&path).unwrap().into(), Some(&path))
        .unwrap();
    let mut out = Vec::new();
    let (mut reserve, mut touch, mut write) = (0, 0, 0);
    if pre != 0 {
        let mut rows = Vec::<[i64; 2]>::new();
        let start = Instant::now();
        rows.try_reserve_exact(4096).unwrap();
        black_box(&mut rows);
        reserve = start.elapsed().as_nanos();
        let start = Instant::now();
        for page in rows.spare_capacity_mut().chunks_mut(256) {
            page[0].write([0, 0]);
        }
        black_box(rows.spare_capacity_mut());
        touch = start.elapsed().as_nanos();
        let m = black_box(1021);
        let start = Instant::now();
        for i in 0..4096 {
            let x = if name == "linear" { i } else { i * 233 % m };
            rows.push([x, i + 1]);
        }
        black_box(&rows);
        write = start.elapsed().as_nanos();
    }
    let start = Instant::now();
    p.run_with_args(&mut out, 65536, Host::Native, &[]).unwrap();
    let elapsed = start.elapsed().as_nanos();
    assert_eq!(out, fs::read(path.with_extension("out")).unwrap());
    println!("{sample},{name},{pre},{reserve},{touch},{write},{elapsed}");
}
