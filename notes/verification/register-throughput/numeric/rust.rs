//! Native Rust reference with ordinary loops, no external numerical library.
use std::hint::black_box;
use std::io::{self, BufRead, Write};

fn dot(x: &[f64], y: &[f64]) -> f64 {
    x.iter().zip(y).fold(0., |sum, (&a, &b)| sum + a * b)
}

fn vector() -> f64 {
    let v: Vec<_> = (0..black_box(200_000))
        .map(|i| f64::from(i - 100_000) * 0.25)
        .collect();
    dot(&v, &v)
}

fn rows(n: usize) -> Vec<f64> {
    let mut a = Vec::with_capacity(n * n);
    for i in 0..n {
        for j in 0..n {
            a.push(if i == j {
                4.
            } else {
                (i as f64 - j as f64) / 256.
            });
        }
    }
    a
}

fn product() -> f64 {
    let n = black_box(256usize);
    let a = rows(n);
    let mut b = Vec::with_capacity(n * n);
    for i in 0..n as i32 {
        for j in 0..n as i32 {
            b.push(f64::from(if i + j < 256 { i + 2 * j - 256 } else { i - j }) / 128.);
        }
    }
    let u = vec![1.; n];
    let mut c = vec![0.; n * n];
    for (src, dst) in a.chunks_exact(n).zip(c.chunks_exact_mut(n)) {
        for (&x, right) in src.iter().zip(b.chunks_exact(n)) {
            for (y, &v) in dst.iter_mut().zip(right) {
                *y += x * v;
            }
        }
    }
    let sums: Vec<_> = c.chunks_exact(n).map(|r| dot(r, &u)).collect();
    dot(&sums, &u)
}

fn gram() -> f64 {
    let n = black_box(96usize);
    let a = rows(n);
    let mut g = vec![0.; n * n];
    for (src, dst) in a.chunks_exact(n).zip(g.chunks_exact_mut(n)) {
        for (y, right) in dst.iter_mut().zip(a.chunks_exact(n)) {
            *y = dot(src, right);
        }
    }
    let g = black_box(g);
    g[0] + g[7 * n + 24] + g[95 * n + 95]
}

fn fib(n: i64) -> i64 {
    if n < 2 { n } else { fib(n - 1) + fib(n - 2) }
}

fn division(n: i64) -> i64 {
    (1..=n).rev().fold(0, |acc, i| acc + i / (-7) + (-i) % 13)
}

fn main() {
    let mut out = io::stdout().lock();
    writeln!(out, "ready").unwrap();
    out.flush().unwrap();
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let (case, count) = line.split_once(' ').unwrap();
        let mut sum = 0.;
        for _ in 0..count.parse::<usize>().unwrap() {
            sum += black_box(match case {
                "0" => vector(),
                "1" => product(),
                "2" => gram(),
                "3" => fib(black_box(24)) as f64,
                "4" => division(black_box(60_000)) as f64,
                _ => unreachable!(),
            });
        }
        writeln!(out, "{sum}").unwrap();
        out.flush().unwrap();
    }
}
