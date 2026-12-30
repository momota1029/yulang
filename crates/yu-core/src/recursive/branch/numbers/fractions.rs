//! The inputs are reduced, with positive denominators. Once we have
//! used the least common denominator, only its shared factor can still
//! cancel. In particular, a long sum of small fractions never needs a
//! gcd of the full numerator and denominator of the partial sum.
use num_bigint::BigInt;
use num_integer::Integer;
use num_rational::BigRational;
use num_traits::{One, ToPrimitive};

pub(super) fn sum(x: BigRational, y: BigRational) -> BigRational {
    let (mut a, mut b) = x.into_raw();
    let (mut c, mut d) = y.into_raw();
    if d.bits() > b.bits() {
        std::mem::swap(&mut a, &mut c);
        std::mem::swap(&mut b, &mut d);
    }
    if let Some(small) = d.to_u32() {
        return small_denominator(a, b, c, small);
    }
    if b == d {
        return BigRational::new(a + c, b);
    }
    // With g = gcd(b,d), u = b/g and v = d/g are coprime.
    // t = a*v + c*u is coprime to u (since a is) and likewise to v.
    // Reduce t/(u*v*g) by gcd(t,g). This also canonicalizes zero.
    let g = b.gcd(&d);
    if g.is_one() {
        return BigRational::new_raw(a * &d + c * &b, b * d);
    }
    let v = d / &g;
    let t = a * &v + c * (&b / &g);
    let h = t.gcd(&g);
    if h.is_one() {
        BigRational::new_raw(t, b * v)
    } else {
        BigRational::new_raw(t / &h, (b / h) * v)
    }
}

// Take the remainder using a single limb even when the numerator is
// negative. Its sign has no bearing on common positive factors.
fn common(n: &BigInt, d: u32) -> u32 {
    if d == 1 {
        return 1;
    }
    let r = (n.magnitude() % d)
        .to_u32()
        .expect("remainder below a u32 divisor");
    d.gcd(&r)
}

fn small_denominator(a: BigInt, b: BigInt, c: BigInt, d: u32) -> BigRational {
    let g = common(&b, d);
    let v = d / g;
    let right = if g == 1 { c * &b } else { c * (&b / g) };
    let t = if v == 1 { a + right } else { a * v + right };
    let h = common(&t, g);
    let (t, b) = if h == 1 { (t, b) } else { (t / h, b / h) };
    BigRational::new_raw(t, if v == 1 { b } else { b * v })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn check(x: &BigRational, y: &BigRational) {
        let z = sum(x.clone(), y.clone());
        // Compare the stored parts, not just the numerical value.
        assert_eq!(z.into_raw(), (x + y).into_raw());
    }

    #[test]
    fn both_signs_zero_mixed_integers_and_cancellation() {
        for i in -8..=8 {
            for j in 1..=9 {
                let x = BigRational::new(i.into(), j.into());
                for k in -7..=7 {
                    for l in 1..=8 {
                        let y = BigRational::new(k.into(), l.into());
                        check(&x, &y);
                    }
                }
                check(&x, &-&x);
            }
        }
    }

    #[test]
    fn overlapping_and_coprime_denominators_across_word_boundaries() {
        for bits in [31usize, 32, 33, 64, 127, 333, 2049] {
            let p = BigInt::one() << bits;
            for d in [&p - 1, &p + 1, p.clone(), BigInt::from(u32::MAX)] {
                for factor in [BigInt::one(), BigInt::from(7), &p + 19] {
                    let x = BigRational::new(-BigInt::from(3), &d * &factor);
                    let y = BigRational::new(&p + 5, (&p + 2) * &factor);
                    check(&x, &y);
                    check(&y, &x);
                    check(&x, &-&y);
                    check(&x, &-&x);
                }
            }
        }
    }
}
