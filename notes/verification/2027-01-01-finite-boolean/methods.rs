//! Compare just the work after the truth table is ready.
use std::hint::black_box;
use std::time::Instant;

const WIDTH: usize = 8;
const BLOCKS: usize = 4;
#[path = "orbit.rs"]
mod orbit;
use orbit::Table;

#[inline(never)]
fn powers(table: &Table, width: usize, mut x: u8, mut n: usize) -> u8 {
    let mut image = [0u8; 256];
    let size = 1usize << width;
    for (i, dest) in image[..size].iter_mut().enumerate() {
        for (j, row) in table[..width].iter().enumerate() {
            *dest |= (((row[i / 64] >> (i % 64)) & 1) as u8) << j;
        }
    }
    while n != 0 {
        if n & 1 != 0 {
            x = image[x as usize];
        }
        n >>= 1;
        if n != 0 {
            let old = image;
            for y in &mut image[..size] {
                *y = old[*y as usize];
            }
        }
    }
    x
}

type Run = fn(&Table, usize, u8, usize) -> u8;

fn main() {
    println!("case\twidth\tsteps\tmethod\tanswer\t0\t1\t2");
    for (name, w, step) in [
        ("cycle", 2, (|x: u8| (x + 1) % 4) as fn(u8) -> u8),
        ("cycle", 4, |x| (x + 1) % 16),
        ("cycle", 8, |x| x.wrapping_add(1)),
        ("short", 8, |x| x ^ 0xff),
        ("transient", 8, |x| x.saturating_add(1)),
    ] {
        let mut table = Table::default();
        for i in 0..1 << w {
            let y = step(i as u8);
            for (j, row) in table[..w].iter_mut().enumerate() {
                row[i / 64] |= u64::from((y >> j) & 1) << (i % 64);
            }
        }
        for n in [64, 4097, 65536] {
            let expected = (0..n).fold(0, |x, _| step(x));
            let mut ns = [[0; 4]; 2];
            let methods = [orbit::run as Run, powers as Run];
            for trial in 0..4 {
                for k in [trial % 2, 1 - trial % 2] {
                    let run = methods[k];
                    assert_eq!(run(&table, w, 0, n), expected);
                    let start = Instant::now();
                    for _ in 0..512 {
                        black_box(run(
                            black_box(&table),
                            black_box(w),
                            black_box(0),
                            black_box(n),
                        ));
                    }
                    ns[k][trial] = start.elapsed().as_nanos();
                }
            }
            for (method, times) in ["orbit", "powers"].iter().zip(ns) {
                println!(
                    "{name}\t{w}\t{n}\t{method}\t{expected}\t{}\t{}\t{}",
                    times[1], times[2], times[3]
                );
            }
        }
    }
}
