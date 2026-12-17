//! The expected words are either exact IEEE landmarks or a separate
//! implementation. Lean independently checks the compiled observations.
use super::{BigInt, Rational, round};
use num_bigint::BigUint;
use num_traits::{One, ToPrimitive};
use std::{fmt::Write, fs};

fn evaluate(n: &BigInt, d: &BigInt) -> u64 {
    let q = Rational::new(n.clone(), d.clone()).unwrap();
    let word = q.to_f64().to_bits();
    assert_eq!(word, round::convert(n, d.magnitude()).to_bits());
    if d.is_one() {
        assert_eq!(word, Rational::integer_float(n).to_bits());
    }
    word
}

#[test]
fn nearest_even_across_exponent_boundaries() {
    let pow = |k: usize| BigInt::one() << k;
    let high = pow(1024) - pow(970);
    let inf = f64::INFINITY.to_bits();
    let least_normal = f64::MIN_POSITIVE.to_bits();
    let one = 1f64.to_bits();
    let cases = [
        (1.into(), pow(1075), 0),
        (3.into(), pow(1076), 1),
        (3.into(), pow(1075), 2),
        (5.into(), pow(1075), 2),
        (pow(53) - 1, pow(1075), least_normal),
        (pow(54) - 3, pow(1076), least_normal - 1),
        (pow(53) + 1, pow(53), one),
        (pow(53) + 3, pow(53), one + 2),
        (pow(54) - 1, pow(54), one),
        (&high - 1, 1.into(), inf - 1),
        (high, 1.into(), inf),
        (pow(1025), 1.into(), inf),
    ];
    for (n, d, expected) in cases {
        assert_eq!(evaluate(&n, &d), expected);
        assert_eq!(evaluate(&-n, &d), (1 << 63) | expected);
    }
    assert_eq!(evaluate(&0.into(), &1.into()), 0);
}

#[test]
fn integer_half_and_distant_sticky_bit() {
    for b in [
        54, 55, 56, 63, 64, 65, 127, 128, 129, 130, 192, 193, 1023, 1024,
    ] {
        let base = BigInt::one() << (b - 1_usize);
        let half = BigInt::one() << (b - 54);
        let midpoint = &base + &half;
        let rank = ((b + 1022) as u64) << 52;
        assert_eq!(evaluate(&midpoint, &1.into()), rank);
        assert_eq!(evaluate(&(&midpoint + 1_u32), &1.into()), rank + 1);
        assert_eq!(
            evaluate(&(&midpoint + (&half << 1_usize)), &1.into()),
            rank + 2
        );
    }
}

#[test]
fn mixed_precision_matches_independent_conversion() {
    let mut seed: u64 = 0xe361_32d2_17f7_072d;
    let mut next = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    for (p_bits, d_bits) in [(64, 64), (64, 256), (256, 64), (2111, 2111), (4096, 2048)] {
        for _ in 0..128 {
            let p = (BigUint::from(next()) << (next() % p_bits)) + next();
            let d = (BigUint::from(next()) << (next() % d_bits)) + 1_u32;
            let n = BigInt::from(p);
            let word = round::convert(&n, &d).to_bits();
            let q = num_rational::BigRational::new_raw(n, BigInt::from(d));
            assert_eq!(word, q.to_f64().unwrap().to_bits(), "{q}");
        }
    }
}

#[test]
fn check_binary64_observations() {
    let mut report = String::from(
        "import Yulang.Binary64Replay\nopen Yulang.Binary64Bands.Plan\nset_option maxRecDepth 4096\n",
    );
    let mut sample = |n: BigInt, d: BigInt| {
        let negative = n.sign() == num_bigint::Sign::Minus;
        let word = evaluate(&n, &d);
        let p = n.magnitude();
        for (bits, expected) in [(word, true), (word ^ 1, false)] {
            writeln!(
                report,
                "example : Observation.check ⟨{negative},{p},{d},{bits}⟩ = {expected} := by decide +kernel"
            )
            .unwrap();
        }
    };
    sample(0.into(), 1.into());
    for (n, d) in [(1, 3), (2, 3), (11, 13), (13, 11), (1, 7), (73, 22)] {
        sample(n.into(), d.into());
        sample((-n).into(), d.into());
    }
    for k in [53_usize, 54, 55, 56, 63, 64, 65, 1023, 1024, 1075, 2048] {
        let x = BigInt::one() << k;
        sample(&x + 3, 1.into());
        sample(&x - 1, 3.into());
        sample((-1).into(), x.clone());
        sample(3.into(), x.clone());
        sample(&x + 77, &x - 1);
    }
    // A carry from a bit outside the two high limbs must be visible.
    let midpoint = (BigInt::one() << 710_usize) + (BigInt::one() << 657_usize);
    sample(midpoint.clone(), 1.into());
    sample(&midpoint + 1, 1.into());
    let limit = (BigInt::one() << 1024_usize) - (BigInt::one() << 970_usize);
    sample(&limit - 1, 1.into());
    sample(-limit, 1.into());
    if let Some(path) = std::env::var_os("YULANG_BINARY64_REPORT") {
        fs::write(path, report).unwrap();
    }
}
