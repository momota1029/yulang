//! A checked subset of std::stats::table::numeric_column. As in
//! BiocExchange.fill_exact, both outputs keep every input position.
use super::{List, Value};

pub(super) fn numbers(items: &[Value]) -> Option<(List, List)> {
    let fields = items.iter().map(|v| match v {
        Value::Text(s) => Some(s.as_ref()),
        _ => None,
    });
    from_fields(fields)
}

pub(super) fn from_fields<'a>(
    fields: impl ExactSizeIterator<Item = Option<&'a str>>,
) -> Option<(List, List)> {
    let (values, present) = collect(fields, Value::Bit, false)?;
    Some((List::floats(values), List::leaf(present)))
}

pub(crate) fn parse_column<'a>(
    items: impl ExactSizeIterator<Item = Option<&'a str>>,
) -> Option<(Vec<f64>, Vec<bool>)> {
    collect(items, std::convert::identity, false)
}

// A required projection consumes only the values. A unit mask needs
// no allocation. A miss retries the ordinary projection, which must
// still diagnose any invalid number before reporting missing fields.
pub(crate) fn required<'a>(
    items: impl ExactSizeIterator<Item = Option<&'a str>>,
) -> Option<Vec<f64>> {
    Some(collect(items, |_| (), true)?.0)
}

pub(in super::super) fn required_list(list: &List) -> Option<List> {
    let values = if let Some(fields) = list.fields() {
        required(fields.map(Some))?
    } else {
        required(list.slice().iter().map(|item| match item {
            Value::Text(s) => Some(s.as_ref()),
            _ => None,
        }))?
    };
    Some(List::floats(values))
}

// Emit the mask in the consumer's representation. Discard both prefixes
// on a miss so the original Yulang loop handles full-width conversion
// and diagnoses the first invalid row.
fn collect<'a, B>(
    items: impl ExactSizeIterator<Item = Option<&'a str>>,
    bit: impl Fn(bool) -> B,
    required: bool,
) -> Option<(Vec<f64>, Vec<B>)> {
    let mut values = Vec::with_capacity(items.len());
    let mut present = Vec::with_capacity(items.len());
    for field in items {
        let Some((value, found)) = number(field?) else {
            return Some((Vec::new(), Vec::new()));
        };
        if required && !found {
            return Some((Vec::new(), Vec::new()));
        }
        values.push(value);
        present.push(bit(found));
    }
    Some((values, present))
}

// All accepted characters are ASCII, so byte counts agree with the
// length limit and fractional digit count in table.yu::decimal_parts.
#[inline]
pub(crate) fn number(s: &str) -> Option<(f64, bool)> {
    let bytes = s.as_bytes();
    if let Some((&first, rest)) = bytes.split_first() {
        let negative = first == b'-';
        let body = if negative || first == b'+' {
            rest
        } else {
            bytes
        };
        if let Some(value) = short_decimal(body) {
            return Some((if negative { -value } else { value }, true));
        }
    }
    extended(s)
}

// Nine bytes bound every prefix by 999,999,999. No per-digit overflow
// checks or exponent tracking are needed. The integer and the divisor
// are both exact in binary64, as for the general converter.
#[inline]
fn short_decimal(body: &[u8]) -> Option<f64> {
    if body.is_empty() || body.len() > 9 {
        return None;
    }
    let mut n = 0u32;
    for (i, &b) in body.iter().enumerate() {
        let d = b.wrapping_sub(b'0');
        if d <= 9 {
            n = n * 10 + u32::from(d);
        } else if b == b'.' && body.len() > 1 {
            let fraction = &body[i + 1..];
            for &digit in fraction {
                let d = digit.wrapping_sub(b'0');
                if d > 9 {
                    return None;
                }
                n = n * 10 + u32::from(d);
            }
            return Some(f64::from(n) / POWERS[fraction.len()]);
        } else {
            return None;
        }
    }
    Some(f64::from(n))
}

fn extended(s: &str) -> Option<(f64, bool)> {
    if matches!(s, "" | "NA") {
        return Some((0.0, false));
    }
    if s.len() > 1024 {
        return None;
    }
    let negative = s.starts_with('-');
    let body = s.strip_prefix(['+', '-']).unwrap_or(s);
    let mut significand = 0i64;
    let mut digits = 0i32;
    let mut point = None;
    let mut power = 0i32;
    for (i, b) in body.bytes().enumerate() {
        match b {
            b'0'..=b'9' => {
                // The previous prefix is at most 2^53, leaving room for
                // one more digit before the exactness test.
                significand = significand * 10 + i64::from(b - b'0');
                if significand > 1 << 53 {
                    return None;
                }
                digits += 1;
            }
            b'.' if point.is_none() => point = Some(digits),
            b'e' | b'E' => {
                power = body[i + 1..].parse().ok()?;
                if !(-1024..=1024).contains(&power) {
                    return None;
                }
                break;
            }
            _ => return None,
        }
    }
    if digits == 0 {
        return None;
    }
    let exponent = power - (digits - point.unwrap_or(digits));
    let scale = *POWERS.get(exponent.unsigned_abs() as usize)?;
    // Both operands are exact binary64 values. A single operation
    // rounds the same integer or ratio as table.yu::parse_number.
    // Apply the sign last so a negative zero survives the conversion.
    let n = significand as f64;
    let value = if exponent < 0 { n / scale } else { n * scale };
    Some((if negative { -value } else { value }, true))
}

// 10^k = 2^k * 5^k and 5^22 < 2^53. Products with any supported
// significand are finite, even when their final rounding is inexact.
const POWERS: [f64; 23] = {
    let mut powers = [1.0; 23];
    let mut i = 1;
    while i < powers.len() {
        powers[i] = powers[i - 1] * 10.0;
        i += 1;
    }
    powers
};

#[cfg(test)]
mod tests {
    use super::*;
    use crate::interval::Rational;
    use num_bigint::BigInt;

    #[test]
    fn missing_and_signed_zero_keep_distinct_bits_and_presence() {
        let fields =
            ["", "-0", "NA", "-.0E+3", "+.125", "2.", "-1.25e-1"].map(|s| Value::Text(s.into()));
        let (values, present) = numbers(&fields).unwrap();
        assert_eq!(
            values.slice(),
            [0.0f64, -0.0, 0.0, -0.0, 0.125, 2.0, -0.125].map(|x| Value::Float(x.to_bits()))
        );
        assert_eq!(
            present.slice(),
            [false, true, false, true, true, true, true].map(Value::Bit)
        );
    }

    #[test]
    fn scaled_significands_match_the_integer_and_rational_converters() {
        for n in [0i64, 1, 37, 999999999999999, (1 << 53) - 1, 1 << 53] {
            for exponent in -22i32..=22 {
                let scale = BigInt::from(10).pow(exponent.unsigned_abs());
                let expected = if exponent < 0 {
                    Rational::new(n.into(), scale).unwrap().to_f64()
                } else {
                    Rational::integer_float(&(BigInt::from(n) * scale))
                };
                let field = format!("{n}e{exponent}");
                let (actual, found) = number(&field).unwrap();
                assert!(found);
                assert_eq!(actual.to_bits(), expected.to_bits(), "{field}");
            }
        }
    }

    #[test]
    fn short_decimals_agree_bitwise_with_extended_conversion() {
        let check = |s: &str| {
            let bits = |(x, present): (f64, bool)| (x.to_bits(), present);
            assert_eq!(number(s).map(bits), extended(s).map(bits), "{s:?}");
        };
        for sign in ["", "-", "+"] {
            for digits in ["", "0", "001", "11111111", "999999999", "1234567890"] {
                check(&format!("{sign}{digits}"));
                for i in 0..=digits.len() {
                    let (a, b) = digits.split_at(i);
                    for sep in [".", "e", "E-", " ", "３", "..", "+", "-", "\0"] {
                        check(&format!("{sign}{a}{sep}{b}"));
                    }
                }
            }
        }
        assert!(short_decimal(b"999999999").is_some());
        assert!(short_decimal(b"1000000000").is_none());
    }

    #[test]
    fn a_miss_discards_the_whole_column() {
        for s in [
            " ",
            "na",
            "NaN",
            "inf",
            "+",
            "-.",
            "++1",
            ".-1",
            "1.2.3",
            "2_3",
            "４",
            " 1",
            "2 ",
            "e1",
            "1E",
            "1e-",
            "1e2e3",
            "1e1.0",
            "1e1025",
            "1e-1025",
            "1e23",
            "0.1e-22",
            "9007199254740993",
        ] {
            assert_eq!(number(s), None, "{s}");
            let fields = ["1.2", "NA", s, "3"].map(|x| Value::Text(x.into()));
            let (values, present) = numbers(&fields).unwrap();
            assert!(
                values.slice().is_empty() && present.slice().is_empty(),
                "{s}"
            );
        }
        assert_eq!(number(&"0".repeat(1024)), Some((0.0, true)));
        assert_eq!(number(&"0".repeat(1025)), None);
        assert!(numbers(&[Value::Bit(false)]).is_none());
        assert!(parse_column([Some("1"), None].into_iter()).is_none());
        assert_eq!(
            parse_column([Some("NA"), Some("1.5")].into_iter()),
            Some((vec![0.0, 1.5], vec![false, true]))
        );
    }
}
