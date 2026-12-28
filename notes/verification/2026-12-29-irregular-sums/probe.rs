// Read each value once. Compare the output bits after every call.
use std::{
    hint::{black_box, select_unpredictable},
    time::Instant,
};
type Sum = fn(&[f64], f64, f64) -> f64;

fn branched(xs: &[f64], limit: f64, mut a: f64) -> f64 {
    for &x in xs {
        if x > limit {
            a += x;
        }
    }
    a
}

fn zero(xs: &[f64], limit: f64, mut a: f64) -> f64 {
    for &x in xs {
        a += if x > limit { x } else { -0.0 };
    }
    a
}

fn select(xs: &[f64], limit: f64, mut a: f64) -> f64 {
    for &x in xs {
        a += select_unpredictable(x > limit, x, -0.0);
    }
    a
}

fn track(xs: &[f64], limit: f64, mut a: f64) -> f64 {
    let mut hit = false;
    let seed = a;
    for &x in xs {
        let yes = x > limit;
        a += select_unpredictable(yes, x, -0.0);
        hit |= yes;
    }
    if hit { a } else { seed }
}

fn choose(xs: &[f64], limit: f64, mut a: f64) -> f64 {
    for &x in xs {
        a = select_unpredictable(x > limit, a + x, a);
    }
    a
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
fn vector(xs: &[f64], limit: f64, a: f64) -> f64 {
    select(xs, limit, a)
}

fn main() {
    let mut jobs: Vec<(&str, Sum)> = vec![
        ("branch", branched),
        ("zero", zero),
        ("select", select),
        ("track", track),
        ("choose", choose),
    ];
    #[cfg(target_arch = "x86_64")]
    if is_x86_feature_detected!("avx2") {
        jobs.push(("avx", |xs, limit, a| unsafe { vector(xs, limit, a) }));
    }
    let mut seed = 0x7010ac31u32;
    println!("task,block,order,method,ns");
    for (case, modulus, shift) in [
        ("noise", 104729, 52364),
        ("take", 1021, 448),
        ("dense", 1021, -1),
        ("rare", 1021, 1019),
        ("alt", 2, 0),
    ] {
        let data: Vec<_> = (0i64..200000)
            .map(|i| {
                let k = if case == "noise" { i * i * 313 } else { i };
                (k % modulus - shift) as f64 * 0.25
            })
            .collect();
        let expect = branched(&data, 0.0, 17.0).to_bits();
        for group in -2..20 {
            for i in (1..jobs.len()).rev() {
                seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
                jobs.swap(i, seed as usize % (i + 1));
            }
            for k in 0..jobs.len() {
                for (pos, &(label, f)) in jobs.iter().cycle().skip(k).take(jobs.len()).enumerate() {
                    let begin = Instant::now();
                    let bits =
                        black_box(f(black_box(&data), black_box(0.0), black_box(17.0))).to_bits();
                    let ns = begin.elapsed().as_nanos();
                    assert_eq!(bits, expect);
                    println!(
                        "{case},{},{pos},{label},{ns}",
                        group * jobs.len() as i32 + k as i32
                    );
                }
            }
        }
    }
}
