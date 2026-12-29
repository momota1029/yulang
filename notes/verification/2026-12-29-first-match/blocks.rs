//! Isolate the choice of inner loop before rebuilding the interpreter.
//! Each time is in ns per call, with both comparisons fixed by the caller.
use std::hint::black_box;
use std::time::Instant;

#[inline]
fn first<const WIDTH: usize>(n: usize, matched: impl Fn(usize) -> bool) -> usize {
    let mut base = 0;
    if WIDTH > 1 {
        while n - base >= WIDTH {
            let mut any = false;
            for j in 0..WIDTH {
                any |= matched(base + j);
            }
            if any {
                break;
            }
            base += WIDTH;
        }
    }
    (base..n).find(|&i| matched(i)).unwrap_or(n)
}

#[derive(Clone, Copy)]
enum Test {
    Integer,
    Real,
    Constant,
}

#[inline(never)]
fn search<const WIDTH: usize>(kind: Test, xs: &[i64]) -> usize {
    let n = xs.len() - 1;
    let x = |i: usize| f64::from_bits(xs[i] as u64);
    match kind {
        Test::Integer => first::<WIDTH>(n, |i| xs[i + 1] < xs[i]),
        Test::Real => first::<WIDTH>(n, |i| x(i + 1) < x(i)),
        Test::Constant => first::<WIDTH>(n, |i| x(i + 1) == 0.0),
    }
}

fn compare<const WIDTH: usize>(name: &str, n: usize, kind: Test, hit: usize) {
    let xs: Vec<i64> = (0..=n)
        .map(|i| {
            let value = if i == hit + 1 { 0 } else { i as i64 + 1 };
            match kind {
                Test::Integer => value,
                _ => (value as f64).to_bits() as i64,
            }
        })
        .collect();
    let calls = if hit < 16 { 100000 } else { 24 };
    let test = |after: bool| {
        let start = Instant::now();
        let mut total = 0;
        for _ in 0..calls {
            let xs = black_box(xs.as_slice());
            total += black_box(if after {
                search::<WIDTH>(kind, xs)
            } else {
                search::<1>(kind, xs)
            });
        }
        let elapsed = start.elapsed();
        assert_eq!(total, calls * hit);
        elapsed.as_nanos() / (calls as u128)
    };
    let order = [0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0];
    for (b, k) in order.into_iter().enumerate() {
        let a = test(k != 0);
        let b1 = test(k == 0);
        let b2 = test(k == 0);
        let a2 = test(k != 0);
        let [w, x, y, z] = if k == 0 {
            [a, a2, b1, b2]
        } else {
            [b1, b2, a, a2]
        };
        println!("{name}-{n}-x{WIDTH},{},{k},{w},{x},{y},{z}", b as i64 - 2);
    }
}

fn cases<const WIDTH: usize>() {
    let n = 65536;
    compare::<WIDTH>("pair", n, Test::Real, n);
    compare::<WIDTH>("signed", n, Test::Integer, n);
    compare::<WIDTH>("scalar", n, Test::Constant, n);
    compare::<WIDTH>("early", n, Test::Real, 1);
    compare::<WIDTH>("middle", n, Test::Real, n / 2 - 1);
    compare::<WIDTH>("last", n, Test::Real, n - 1);
}

fn main() {
    println!("task,block,first,before_0,before_1,after_0,after_1");
    cases::<8>();
    cases::<16>();
    cases::<32>();
}
