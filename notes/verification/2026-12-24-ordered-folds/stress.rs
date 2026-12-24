//! Exercise the production interval checker against a separate sequential
//! implementation. See verification.md for extracting Sum from residual.rs.
include!(env!("SUM_RS"));

#[path = "../../../crates/yu-core/src/effect/nominal/syntax/script/cps/program/machine/lanes/portable/packed/residual/interval.rs"]
mod interval;

fn bits(x: f64) -> u64 {
    if x.is_nan() {
        f64::NAN.to_bits()
    } else {
        x.to_bits()
    }
}

fn main() {
    let mut rng = 0x60dfcdd6c610bd05u64;
    let mut word = || {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        rng
    };
    let mut totals = [0usize; 3];
    let mut accepted = [0usize; 2];
    // Both edges of a binade and arbitrary mantissas in between.
    for case in 0..100_000 {
        let e = 89 + word() % 1957;
        let base = f64::from_bits(e << 52);
        let step = base * f64::EPSILON;
        let sig = if word() & 1 == 1 { 1.0 } else { -1.0 };
        let s = sig
            * match case % 6 {
                0 => base + step * (word() % 1048576) as f64,
                1 => 2.0 * base - step * (word() % 1048576) as f64,
                _ => f64::from_bits((e << 52) | (word() & ((1 << 52) - 1))),
            };
        let c = sig
            * match case % 10 {
                0 => 0.,
                1 => -step * 0.5,
                2 => step * 64.,
                3 => -(step * 128.).next_down(),
                4 => f64::from_bits(word()),
                5 => step * ((word() % 64) as f64 * 0.25),
                _ => f64::from_bits(((e - 42 - word() % 36) << 52) | (word() & ((1 << 52) - 1))),
            };
        let mut inputs = [0i64; 385];
        let n = 128 + (word() % 258) as usize;
        let mut lo = f64::INFINITY;
        let dir = if word() & 1 == 1 { 1.0 } else { -1.0 };
        // The first distribution has a known common sign. The next two
        // mix signs over a wide or a narrow range of exponents.
        let mode = word() % 3;
        let spread = [28, 62, 36][mode as usize];
        for out in &mut inputs[..n] {
            let z = word();
            let x = match z % 1024 {
                0..=2 if case % 2 == 0 => step * ((z >> 14) % 256) as f64 + step * 0.5,
                3..=5 => 0.0,
                6 if case % 8 == 0 => f64::from_bits(word() & 0x7fff_ffff_ffff_ffff),
                _ => {
                    let exponent = e - 10 - (z >> 21) % spread;
                    f64::from_bits((exponent << 52) | (word() & ((1 << 52) - 1)))
                }
            };
            lo = lo.min(x);
            let sign = if mode == 0 || z >> 63 == 0 { dir } else { -dir };
            *out = (sign * x).to_bits() as i64;
        }
        let xs = &inputs[..n];
        // Evaluate each addition on the evolving sum, including ties.
        let mut total = s;
        let mut low = c;
        for &v in xs {
            let x = real(v);
            let next = total + x;
            let err = if total.abs() > x.abs() {
                (total - next) + x
            } else {
                (x - next) + total
            };
            low += err;
            total = next;
        }
        let floor = if mode == 0 && lo.is_finite() {
            Some(lo)
        } else {
            None
        };
        let (pair, ac) = interval::run::<true>(Sum(s, c), xs, xs, floor, |x, _| x);
        let (plain, bc) = interval::run::<false>(Sum(s, 0.0), xs, xs, floor, |x, _| x);
        assert_eq!(
            [bits(pair.0), bits(pair.1), bits(plain.0)],
            [bits(total), bits(low), bits(total)],
            "case {case}"
        );
        totals[mode as usize] += n;
        accepted[0] += ac;
        accepted[1] += bc;
    }
    println!("100000 cases, rows {totals:?}, accepted {accepted:?}");
}
