use std::hint::black_box;
use std::io::{self, BufRead};
use std::time::Instant;

fn main() {
    const N: usize = 200000;
    let mut args = std::env::args().skip(1);
    let op = args.next().unwrap();
    let expected: Vec<f64> = args.map(|x| x.parse().unwrap()).collect();
    let x: Vec<f64> = (0..N + 3)
        .map(|i| 0.25 * (i % 1021) as f64 - 112.0)
        .collect();
    let ids: Vec<usize> = (0..N).map(|i| (131071 * i) % N).collect();
    println!("ready");
    for line in io::stdin().lock().lines() {
        line.unwrap();
        let start = Instant::now();
        let xs = black_box(&x);
        let out: Vec<f64> = match op.as_str() {
            "0" => (0..N).map(|i| xs[i + 1] - xs[i]).collect(),
            "1" => (0..N).map(|i| xs[i] - xs[N - 1 - i]).collect(),
            "2" => ids.iter().map(|&i| xs[i]).collect(),
            _ => unreachable!(),
        };
        black_box(&out);
        let ns = start.elapsed().as_nanos();
        assert_eq!(out.len(), N);
        assert_eq!(
            [0, 1, 1020, N / 2, N - 1].map(|i| out[i]).as_slice(),
            expected
        );
        println!("{ns}");
    }
}
