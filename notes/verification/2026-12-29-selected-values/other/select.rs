use std::hint::black_box;
use std::io::{self, BufRead};
use std::time::Instant;

fn main() {
    let x: Vec<f64> = (0..200_000)
        .map(|i| 0.25 * f64::from((7919 * i) % 16381) - 1024.0)
        .collect();
    println!("ready");
    for line in io::stdin().lock().lines() {
        line.unwrap();
        let t = Instant::now();
        let mut p = Vec::with_capacity(x.len());
        p.extend(black_box(&x).iter().copied().filter(|&v| v > 750.0));
        let ns = t.elapsed().as_nanos();
        assert_eq!(p.len(), 113350);
        assert_eq!(&p[..3], &[955.75, 2935.5, 820.0]);
        assert_eq!(p[p.len() / 2], 1400.5);
        assert_eq!(p[p.len() - 1], 1845.25);
        println!("{ns}");
    }
}
