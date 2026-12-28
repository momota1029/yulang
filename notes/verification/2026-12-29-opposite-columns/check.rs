#[derive(Clone, Copy, PartialEq)]
enum Arithmetic {
    Add,
    Sub,
    Mul,
    Div,
    Eq,
}
#[path = "opposite.rs"]
mod opposite;
fn compare<const X: bool, const Y: bool>(x: &[i64], y: &[i64], op: Arithmetic) {
    let n = x.len();
    let mut out = vec![12, 17, 21];
    out.reserve_exact(n);
    assert!(is_x86_feature_detected!("avx2"));
    unsafe { opposite::run::<X, Y>(op, x, y, &mut out) };
    assert_eq!(out.len(), 3 + 4 * (n / 4));
    assert_eq!(&out[..3], &[12, 17, 21]);
    for (i, &v) in out[3..].iter().enumerate() {
        let a = f64::from_bits(x[if X { n - 1 - i } else { i }] as u64);
        let b = f64::from_bits(y[if Y { n - 1 - i } else { i }] as u64);
        use Arithmetic::*;
        let z = match op {
            Add => a + b,
            Sub => a - b,
            Mul => a * b,
            Div => a / b,
            Eq => unreachable!(),
        };
        assert_eq!(v, (if z.is_nan() { f64::NAN } else { z }).to_bits() as i64);
    }
}
fn main() {
    use Arithmetic::*;
    let _ = Eq;
    let values = [
        -0.0_f64,
        0.0,
        1.0,
        -2.5,
        f64::INFINITY,
        -f64::INFINITY,
        f64::MAX,
        f64::MIN_POSITIVE,
        f64::from_bits(1),
        f64::from_bits(0xfff0_0000_0000_0001),
        f64::NAN,
    ];
    let mut a = Vec::new();
    let mut b = Vec::new();
    for n in 0..=520 {
        for op in [Add, Sub, Mul, Div] {
            compare::<true, false>(&a, &b, op);
            compare::<false, true>(&a, &b, op);
            compare::<true, true>(&a, &b, op);
        }
        a.push(values[n % values.len()].to_bits() as i64);
        b.push(values[n / values.len() % values.len()].to_bits() as i64);
    }
    println!("ok")
}
