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
        let mut pairs = [(0, 0); 64];
        let mut total = 0i64;
        for &x in &xs[p..p + 4096] {
            let pair = &mut pairs[x as usize & 63];
            if pair.0 != x {
                *pair = (x, value(x));
            }
            total += pair.1;
        }
        let ns = a.elapsed().as_nanos();
        println!("{total} {ns}");
    }
}
