use num_bigint::BigInt;
use std::time::Instant;

// The pair is F(n), F(n+1). The specialized recurrence needs three
// multiplications per bit, independent of the binary expansion.
fn pair(n: usize) -> (BigInt, BigInt) {
    if n == 0 {
        return (0.into(), 1.into());
    }
    let (a, b) = pair(n >> 1);
    let c = &a * ((&b << 1usize) - &a);
    let d = &a * &a + &b * &b;
    if n & 1 == 0 {
        (c, d)
    } else {
        {
            let next = c + &d;
            (d, next)
        }
    }
}

fn main() {
    let n: usize = std::env::args().nth(1).unwrap().parse().unwrap();
    for i in 0..15 {
        let start = Instant::now();
        let (a, _) = pair(n + i);
        let ns = start.elapsed().as_nanos();
        println!("{a} {ns}");
    }
}
