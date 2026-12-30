//! Dispatch once per independent column. The temporary column can
//! contain wrapped values only until its overflow flag is inspected.
use super::*;

pub(in super::super) fn binary(
    a: &Column,
    b: &Column,
    dest: &mut [i64],
    kind: Kind,
    op: Arithmetic,
    exposed: bool,
) -> Option<()> {
    use Arithmetic::*;
    match (kind, op) {
        (Kind::Real, Add) if !exposed => raw(a, b, dest, |x, y| x + y),
        (Kind::Real, Sub) if !exposed => raw(a, b, dest, |x, y| x - y),
        (Kind::Real, Mul) if !exposed => raw(a, b, dest, |x, y| x * y),
        (Kind::Real, Div) if !exposed => raw(a, b, dest, |x, y| x / y),
        (Kind::Real, Add) => pairs(a, b, dest, |x, y| real_word(Add, x, y)),
        (Kind::Real, Sub) => pairs(a, b, dest, |x, y| real_word(Sub, x, y)),
        (Kind::Real, Mul) => pairs(a, b, dest, |x, y| real_word(Mul, x, y)),
        (Kind::Real, Div) => pairs(a, b, dest, |x, y| real_word(Div, x, y)),
        (Kind::Real, Eq) => pairs(a, b, dest, |x, y| real_word(Eq, x, y)),
        (Kind::Real, Less) => pairs(a, b, dest, |x, y| real_word(Less, x, y)),
        (Kind::Real, Greater) => pairs(a, b, dest, |x, y| real_word(Greater, x, y)),
        (_, Add) => return checked(a, b, dest, i64::overflowing_add),
        (_, Sub) => return checked(a, b, dest, i64::overflowing_sub),
        (_, Mul) => return checked(a, b, dest, i64::overflowing_mul),
        (_, Div) => return None,
        (_, Eq) => pairs(a, b, dest, |x, y| i64::from(x == y)),
        (_, Less) => pairs(a, b, dest, |x, y| i64::from(x < y)),
        (_, Greater) => pairs(a, b, dest, |x, y| i64::from(x > y)),
    }
    Some(())
}

#[inline(always)]
pub(super) fn real_word(op: Arithmetic, x: i64, y: i64) -> i64 {
    match op.real(f64::from_bits(x as u64), f64::from_bits(y as u64)) {
        Value::Float(bits) => bits as i64,
        Value::Bit(b) => i64::from(b),
        _ => unreachable!("binary64 arithmetic returns a float or comparison"),
    }
}

#[inline]
fn raw(a: &Column, b: &Column, dest: &mut [i64], op: impl Fn(f64, f64) -> f64) {
    pairs(a, b, dest, |x, y| {
        op(f64::from_bits(x as u64), f64::from_bits(y as u64)).to_bits() as i64
    });
}

#[inline]
fn pairs(a: &Column, b: &Column, dest: &mut [i64], mut f: impl FnMut(i64, i64) -> i64) {
    for ((z, &x), &y) in dest.iter_mut().zip(a).zip(b) {
        *z = f(x, y);
    }
}

#[inline]
fn checked(
    a: &Column,
    b: &Column,
    dest: &mut [i64],
    op: impl Fn(i64, i64) -> (i64, bool),
) -> Option<()> {
    let mut overflow = false;
    pairs(a, b, dest, |x, y| {
        let (v, bad) = op(x, y);
        overflow |= bad;
        v
    });
    (!overflow).then_some(())
}
