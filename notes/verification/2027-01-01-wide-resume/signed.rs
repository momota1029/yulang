// Local experiment appended to the remainder module by signed.sh.
// The last-three-bits rule comes from Momota (2018).
use std::{hint::black_box, io::Write, time::Instant};

// Store two bits per digit. Code 2 means -1. Start at X.
fn digits(mut n: usize) -> (u64, usize) {
    assert!((1..=1 << 20).contains(&n));
    let (mut plan, mut len) = (0u64, 0);
    while n > 1 {
        let back = n & 7 == 7;
        let op = if back { 2 } else { n & 1 };
        plan |= (op as u64) << (2 * len);
        n = (n >> 1) + usize::from(back);
        len += 1;
    }
    (plan, len)
}

fn signed<const THREE: bool>(s: i64, t: i64, n: usize) -> Option<Poly> {
    debug_assert!(matches!(s, 1 | -1) && t != 0);
    debug_assert!(!THREE || (s, t) == (1, 1));
    let (plan, len) = digits(n);
    let (s, t) = (i128::from(s), i128::from(t));
    let (mut u, mut v) = (BigInt::one(), BigInt::ZERO);
    let mut norm = -s;
    for k in (0..len).rev() {
        let uu = mul(&u, &u)?;
        let vv = mul(&v, &v)?;
        let mut a = if THREE {
            mul(&u, &(&u + (&v << 1usize)))?
        } else {
            let mut cross = BigInt::from(norm) - &vv;
            add_scaled(&mut cross, &uu, s)?;
            let mut a = exact(cross, t)? << 1usize;
            add_scaled(&mut a, &uu, t)?;
            a
        };
        let mut b = vv;
        add_scaled(&mut b, &uu, s)?;
        (u, v, norm) = match (plan >> (2 * k)) & 3 {
            0 => (a, b, 1),
            1 => {
                add_scaled(&mut b, &a, t)?;
                (b, if s == 1 { a } else { -a }, -s)
            }
            2 => {
                // X^-1 = s(X-t) in the quotient.
                let next = if s == 1 { b } else { -b };
                add_scaled(&mut a, &next, -t)?;
                (next, a, -s)
            }
            _ => unreachable!(),
        }
    }
    Some([v, u, BigInt::ZERO])
}

#[test]
fn verify_signed() {
    for s in [-1, 1] {
        for t in [-3, -1, 1, 3] {
            let (mut u, mut v) = (BigInt::one(), BigInt::ZERO);
            for n in 1..=1024 {
                let expected = [v.clone(), u.clone(), BigInt::ZERO];
                assert_eq!(signed::<false>(s, t, n).unwrap(), expected);
                if (s, t) == (1, 1) {
                    assert_eq!(signed::<true>(s, t, n).unwrap(), expected);
                }
                (u, v) = (&u * t + v, u * s);
            }
        }
    }
}

#[test]
fn measure_signed() {
    let mut out = std::fs::File::create(std::env::var_os("TABLE").unwrap()).unwrap();
    writeln!(
        out,
        "n\treps\ttrial\tbinary_ns\tsigned_ns\tthree_ns\tbits\tmoves\tsigned_bits\tsigned_moves"
    )
    .unwrap();
    for n in [
        15usize, 255, 1023, 4095, 16383, 16384, 28671, 65535, 1000000,
    ] {
        let expected = quadratic(1, 1, n).unwrap();
        let (plan, len) = digits(n);
        let reps = (200000 / n).clamp(1, 256);
        for trial in -3i32..9 {
            let mut times = [0; 3];
            for i in 0..3 {
                let index = ((trial + 3) as usize + i) % 3;
                let mut result = None;
                let start = Instant::now();
                for _ in 0..reps {
                    result = black_box(match index {
                        0 => quadratic(1, 1, black_box(n)),
                        1 => signed::<false>(1, 1, black_box(n)),
                        _ => signed::<true>(1, 1, black_box(n)),
                    });
                }
                times[index] = start.elapsed().as_nanos();
                assert_eq!(result.as_ref(), Some(&expected));
            }
            let [a, b, c] = times;
            writeln!(
                out,
                "{n}\t{reps}\t{trial}\t{a}\t{b}\t{c}\t{}\t{}\t{len}\t{}",
                n.ilog2(),
                n.count_ones() - 1,
                plan.count_ones()
            )
            .unwrap();
        }
    }
}
