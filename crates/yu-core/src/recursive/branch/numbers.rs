//! Primitive numeric values and resolved operators, corresponding to
//! Fresh.Number and Fresh.Interval.UnionFlow.Cast.
use super::{Base, Expr, Op, Union, Value, cases::Input};
use crate::fatal::Exit;
use num_rational::BigRational;
use num_traits::Zero;
use serde::{Deserialize, Serialize};
use std::{fmt, sync::Arc};

mod fractions;

pub use crate::interval::Rational;

// Fresh.Number.showFloat. An odd numerator over 2^k needs exactly k
// decimal places because multiplying by 5^k leaves a final 5 for k > 0.
// Integers and both signed zeros keep one fractional digit.
pub(super) fn display(x: f64, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    let bits = x.to_bits();
    let fraction = bits & ((1 << 52) - 1);
    let (significand, shift) = match ((bits >> 52) & 0x7ff) as i32 {
        0x7ff => return write!(f, "{x}"),
        0 if fraction == 0 => return write!(f, "{x:.1}"),
        0 => (fraction, -1074),
        exponent => (fraction | (1 << 52), exponent - 1023 - 52),
    };
    let zeros = significand.trailing_zeros();
    let power = shift + zeros as i32;
    // shift <= 11 keeps the whole part below 2^64. For a reduced
    // fraction r / 2^k, each block of 19 digits absorbs 19 factors of
    // two. Split r * 5^19 at bit k-19 for the block and next remainder.
    if power >= -63 && shift <= 11 {
        let odd = significand >> zeros;
        let sign = if x.is_sign_negative() { "-" } else { "" };
        if power >= 0 {
            return write!(f, "{sign}{}.0", odd << power);
        }
        let mut k = (-power) as usize;
        let whole = odd >> k;
        let mut r = odd & ((1 << k) - 1);
        write!(f, "{sign}{whole}.")?;
        while k > 19 {
            k -= 19;
            let product = u128::from(r) * 5_u128.pow(19);
            let digits = (product >> k) as u64;
            r = product as u64 & ((1 << k) - 1);
            write!(f, "{digits:019}")?;
        }
        // The last product is below 10^k <= 10^19 < 2^64.
        let digits = r * 5u64.pow(k as u32);
        return write!(f, "{digits:0k$}");
    }
    let places = (-power).max(1) as usize;
    write!(f, "{x:.places$}")
}

impl Union {
    pub(crate) fn widening(self) -> Option<Base> {
        if self.contains(Base::Float) {
            Some(Base::Float)
        } else if self.contains(Base::Rat) {
            Some(Base::Rat)
        } else {
            None
        }
    }

    pub(super) fn converted(self, target: Base) -> Option<Self> {
        if !matches!(target, Base::Rat | Base::Float) {
            return None;
        }
        let mut result = self;
        for a in [Base::Int, Base::Rat] {
            if self.contains(a) && a.below(target) {
                result = result.without(a).join(Self::atom(target));
            }
        }
        Some(result)
    }
}

impl Value {
    pub fn float(x: f64) -> Self {
        Self::Float(x.to_bits())
    }

    /// Form the display payload without a temporary heap string on the
    /// common fixed-point path. Keep unbounded output for extreme values.
    pub(super) fn display_text(&self) -> Self {
        #[cfg(feature = "syntax")]
        if let Self::Float(bits) = self {
            use fmt::Write;
            // All exponents from -11 through 63 fit the block renderer:
            // at most 63 fractional digits, or a 20-digit integer.
            if (1012..=1086).contains(&((bits >> 52) & 0x7ff)) {
                let mut text = arrayvec::ArrayString::<68>::new();
                if write!(text, "{self}").is_ok() {
                    return Self::Text(text.as_str().into());
                }
            }
        }
        Self::Text(self.to_string().into())
    }

    fn rational(self) -> Option<BigRational> {
        match self {
            Self::Num(n) => Some(BigRational::from_integer(n)),
            Self::Rat(q) => Some(Arc::unwrap_or_clone(q.0)),
            _ => None,
        }
    }

    pub(super) fn real(&self) -> Option<f64> {
        match self {
            Self::Float(bits) => Some(f64::from_bits(*bits)),
            Self::Num(n) => Some(Rational::integer_float(n)),
            Self::Rat(q) => Some(q.to_f64()),
            _ => None,
        }
    }

    /// Union annotations leave unrelated tags alone.
    pub(crate) fn convert(self, to: Base) -> Option<Self> {
        match (self, to) {
            (Self::Num(n), Base::Rat) => Some(Self::Rat(Rational::from_integer(n))),
            (x @ (Self::Num(_) | Self::Rat(_)), Base::Float) => Some(Self::float(x.real()?)),
            (x, _) => Some(x),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Arithmetic {
    Add,
    Sub,
    Mul,
    Div,
    Eq,
    Less,
    Greater,
}

impl Arithmetic {
    pub(super) fn output(self, domain: Base) -> Base {
        if matches!(self, Self::Eq | Self::Less | Self::Greater) {
            Base::Bool
        } else {
            domain
        }
    }

    fn exact(self, x: BigRational, y: BigRational) -> Exit<Value> {
        let q = match self {
            Self::Add => fractions::sum(x, y),
            Self::Sub => fractions::sum(x, -y),
            Self::Mul => x * y,
            Self::Div if y.is_zero() => return Exit::Abort("division by zero".into()),
            Self::Div => x / y,
            Self::Eq => return Exit::Return(Value::Bit(x == y)),
            Self::Less => return Exit::Return(Value::Bit(x < y)),
            Self::Greater => return Exit::Return(Value::Bit(x > y)),
        };
        Exit::Return(Value::Rat(Rational(Arc::new(q))))
    }

    #[inline]
    pub(crate) fn real(self, x: f64, y: f64) -> Value {
        let z = match self {
            Self::Add => x + y,
            Self::Sub => x - y,
            Self::Mul => x * y,
            Self::Div => x / y,
            Self::Eq => return Value::Bit(x == y),
            Self::Less => return Value::Bit(x < y),
            Self::Greater => return Value::Bit(x > y),
        };
        // The reference semantics chooses the positive quiet NaN.
        Value::float(if z.is_nan() { f64::NAN } else { z })
    }
}

// Retain the homogeneous chain optimization when no operator in
// the program can acquire a rational, floating or text operand.
impl Expr {
    pub(super) fn may_widen(&self) -> bool {
        match self {
            Self::Literal(x) => matches!(x, Value::Rat(_) | Value::Float(_) | Value::Text(_)),
            Self::Read(_) | Self::Capture(_) => false,
            Self::Action(a) => a.result.widening().is_some() || a.result.contains(Base::Str),
            Self::Numeric(..) => true,
            Self::Binary(op, x, y) => {
                matches!(
                    op,
                    Op::Div
                        | Op::Real(_)
                        | Op::Rational(_)
                        | Op::Append
                        | Op::TextEq
                        | Op::TextLess
                        | Op::TextGreater
                ) || x.may_widen()
                    || y.may_widen()
            }
            Self::Branch(c, x, y) => c.may_widen() || x.may_widen() || y.may_widen(),
            Self::Select(rows, fallback) => {
                rows.iter().any(|(c, x)| c.may_widen() || x.may_widen()) || fallback.may_widen()
            }
            Self::Make(_, _, arg) => arg.as_deref().is_some_and(Self::may_widen),
            Self::Case(_, input) => may_widen_input(input),
            Self::Ascribe(ty, x) => {
                ty.widening().is_some() || ty.contains(Base::Str) || x.may_widen()
            }
            Self::Call(_, x) | Self::Index(_, x) | Self::CapturedIndex(_, x) | Self::Abort(x) => {
                x.may_widen()
            }
            Self::Display(_) | Self::Format(..) => true,
        }
    }
}

fn may_widen_input(input: &Input<Box<super::action::Closed>>) -> bool {
    match input {
        Input::Make(_, x) => x.as_ref().is_some_and(Expr::may_widen),
        Input::Value(_, x) => x.may_widen(),
        Input::Branch(c, x, y) => c.may_widen() || may_widen_input(x) || may_widen_input(y),
    }
}

impl Op {
    #[cfg(feature = "syntax")]
    pub(super) fn borrowed(self, left: &Value, right: &Value) -> Option<Exit<Value>> {
        // A direct initializer reads immutable register or literal values.
        // Only division and exact rationals need owned numerators here.
        use Value::Num;
        let value = match (self, left, right) {
            (Self::Add, Num(x), Num(y)) => Num(x + y),
            (Self::Sub, Num(x), Num(y)) => Num(x - y),
            (Self::Mul, Num(x), Num(y)) => Num(x * y),
            (Self::Real(op), x, y) => op.real(x.real()?, y.real()?),
            (Self::Div | Self::Rational(_), _, _) => {
                return self.apply(left.clone(), right.clone());
            }
            _ => self.compare_or_append(left, right)?,
        };
        Some(Exit::Return(value))
    }

    pub(crate) fn apply(self, left: Value, right: Value) -> Option<Exit<Value>> {
        use Value::Num;
        let result = match (self, left, right) {
            (Self::Add, Num(x), Num(y)) => Num(x + y),
            (Self::Sub, Num(x), Num(y)) => Num(x - y),
            (Self::Mul, Num(x), Num(y)) => Num(x * y),
            (Self::Div, Num(x), Num(y)) => match Rational::new(x, y) {
                Some(q) => Value::Rat(q),
                None => return Some(Exit::Abort("division by zero".into())),
            },
            (Self::Real(op), x, y) => op.real(x.real()?, y.real()?),
            (Self::Rational(op), x, y) => return Some(op.exact(x.rational()?, y.rational()?)),
            (op, x, y) => op.compare_or_append(&x, &y)?,
        };
        Some(Exit::Return(result))
    }

    fn compare_or_append(self, left: &Value, right: &Value) -> Option<Value> {
        use Value::{Bit, Num, Text};
        Some(match (self, left, right) {
            (Self::Eq, Num(x), Num(y)) => Bit(x == y),
            (Self::TextEq, Text(x), Text(y)) => Bit(x == y),
            // UTF-8 preserves scalar order, including the proper-prefix case.
            (Self::TextLess, Text(x), Text(y)) => Bit(x < y),
            (Self::TextGreater, Text(x), Text(y)) => Bit(x > y),
            (Self::Less, Num(x), Num(y)) => Bit(x < y),
            (Self::Greater, Num(x), Num(y)) => Bit(x > y),
            (Self::Append, Text(a), Text(b)) => append(a, b),
            _ => return None,
        })
    }
}

pub(super) fn append(a: &str, b: &str) -> Value {
    let mut s = String::with_capacity(a.len() + b.len());
    s.push_str(a);
    s.push_str(b);
    Value::Text(s.into())
}

#[test]
fn binary64_display_matches_the_full_decimal_expansion() {
    fn check(bits: u64) {
        for sign in [0, 1_u64 << 63] {
            let x = f64::from_bits(bits | sign);
            let expected = if x.is_finite() {
                let mut digits = format!("{x:.1074}");
                digits.truncate(digits.trim_end_matches('0').len());
                if digits.ends_with('.') {
                    digits.push('0');
                }
                digits
            } else {
                x.to_string()
            };
            assert_eq!(
                Value::float(x).display_text(),
                Value::Text(expected.as_str().into())
            );
            assert_eq!(
                Value::float(x).to_string(),
                expected,
                "{:016x}",
                x.to_bits()
            );
        }
    }

    for x in [0.1, 3.125, 19.03125, f64::MAX, f64::INFINITY, f64::NAN] {
        check(x.to_bits());
    }
    // Include zero, both sides of the normal boundary, powers of two,
    // neighboring values and the transition to integer spacing.
    for e in [
        0_u64, 1, 2, 510, 1022, 1023, 1024, 1074, 1075, 1076, 1086, 1087, 2046,
    ] {
        for fraction in [0_u64, 1, 1 << 51, (1 << 52) - 1] {
            check((e << 52) | fraction);
        }
    }
    // Check block boundaries and the first fallback, including long runs
    // of zeros both before and after a nonzero block.
    for k in 1..=64 {
        let scale = 2f64.powi(k);
        for n in [
            1.0,
            3.0,
            (1u64 << 53) as f64 - 1.0,
            scale - 1.0,
            5.0 * scale + 1.0,
        ] {
            check((n / scale).to_bits());
        }
    }
    for bit in 0..52 {
        check((1023_u64 << 52) | (1 << bit));
    }
}
