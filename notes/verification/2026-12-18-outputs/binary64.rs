//! Benchmark the ordinary Rust conversion on already-constructed values.
#[path = "../../../crates/yu-core/src/interval/rational/round.rs"]
mod round;
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, ToPrimitive};
use std::{hint::black_box, time::Instant};

fn sample<T>(xs: &[T], reps: usize, f: impl Fn(&T) -> f64) -> f64 {
    let start = Instant::now();
    for _ in 0..reps {
        for x in xs {
            black_box(f(black_box(x)));
        }
    }
    start.elapsed().as_secs_f64() * 1e9 / ((xs.len() * reps) as f64)
}

fn compare<T>(name: &str, xs: &[T], old: impl Fn(&T) -> f64, new: impl Fn(&T) -> f64) {
    for x in xs {
        assert_eq!(old(x).to_bits(), new(x).to_bits(), "{name}");
    }
    let first = sample(xs, 30, &old).min(sample(xs, 30, &new));
    let reps = ((2_000_000.0 / (first * xs.len() as f64)) as usize).clamp(2, 20_000);
    let mut a = Vec::new();
    let mut b = Vec::new();
    for i in 0..13 {
        if i % 2 == 0 {
            a.push(sample(xs, reps, &old));
            b.push(sample(xs, reps, &new));
        } else {
            b.push(sample(xs, reps, &new));
            a.push(sample(xs, reps, &old));
        }
    }
    a.sort_by(f64::total_cmp);
    b.sort_by(f64::total_cmp);
    println!("{name}\t{:.2}\t{:.2}\t{:.3}", a[6], b[6], a[6] / b[6]);
}

fn main() {
    println!("path\tprevious_ns\tgenerated_ns\tprevious_over_generated");
    for size in [
        20, 53, 54, 55, 56, 63, 64, 65, 100, 127, 128, 129, 900, 1024, 1500,
    ] {
        let xs: Vec<BigInt> = (0..128)
            .map(|i| (BigInt::from(i + 129) << (size - 8) as usize) + i)
            .collect();
        compare(
            &format!("integer_{size}"),
            &xs,
            |n| n.to_f64().unwrap(),
            round::integer,
        );
    }
    for (p, d) in [
        (20, 20),
        (53, 53),
        (60, 30),
        (30, 60),
        (60, 60),
        (200, 60),
        (60, 200),
        (800, 800),
        (2000, 2000),
        (50, 1500),
        (1500, 50),
    ] {
        let qs: Vec<BigRational> = (0..128)
            .map(|i| {
                BigRational::new(
                    (BigInt::from(i + 128) << (p - 8) as usize) + (2 * i + 7),
                    (BigInt::one() << (d - 1) as usize) + (6 * i + 1),
                )
            })
            .collect();
        compare(
            &format!("fraction_{p}_{d}"),
            &qs,
            |q| q.to_f64().unwrap(),
            |q| round::convert(q.numer(), q.denom().magnitude()),
        );
    }
}
