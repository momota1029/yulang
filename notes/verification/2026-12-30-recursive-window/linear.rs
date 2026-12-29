use num_bigint::BigInt;
use std::time::Instant;

fn main() {
    let n: usize = std::env::args().nth(1).unwrap().parse().unwrap();
    for i in 0..15 {
        let start = Instant::now();
        let (mut a, mut b) = (BigInt::from(0), BigInt::from(1));
        for _ in 0..n + i {
            a += &b;
            std::mem::swap(&mut a, &mut b);
        }
        let ns = start.elapsed().as_nanos();
        println!("{a} {ns}");
    }
}
