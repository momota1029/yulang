use std::time::Instant;

fn value(n: i64) -> i64 {
    let (mut a, mut b) = (0, 1);
    for _ in 0..n {
        (a, b) = (b, a + b);
    }
    a
}

fn main() {
    let xs: Vec<_> = (0i64..4111)
        .map(|i| 3 + (i * i * 313 + 17 * i) % 53)
        .collect();
    for p in 0..15 {
        let a = Instant::now();
        let total: i64 = xs[p..p + 4096].iter().copied().map(value).sum();
        let ns = a.elapsed().as_nanos();
        println!("{total} {ns}");
    }
}
