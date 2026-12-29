//! Two squares per bit with consecutive terms and Cassini's identity.
use num_bigint::BigInt;
use std::time::Instant;

fn fib(n: usize) -> BigInt {
    let (mut x, mut y) = (BigInt::from(0), BigInt::from(1));
    let mut sign = 1i32;
    for bit in (0..=n.ilog2()).rev() {
        let a = &x * &x;
        let b = &y * &y;
        let mut cross = &b - &a;
        cross -= sign;
        let even = (cross << 1usize) - &a;
        let odd = a + b;
        if (n >> bit) & 1 == 0 {
            (x, y, sign) = (even, odd, 1);
        } else {
            let next = even + &odd;
            (x, y, sign) = (odd, next, -1);
        }
    }
    x
}

fn main() {
    let n: usize = std::env::args().nth(1).unwrap().parse().unwrap();
    for i in 0..15 {
        let start = Instant::now();
        let x = fib(n + i);
        let ns = start.elapsed().as_nanos();
        println!("{x} {ns}");
    }
}
