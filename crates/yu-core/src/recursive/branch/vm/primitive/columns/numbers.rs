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
    let (values, present) = collect(fields, Value::Bit)?;
    Some((List::floats(values), List::leaf(present)))
}

pub(crate) fn parse_column<'a>(
    items: impl ExactSizeIterator<Item = Option<&'a str>>,
) -> Option<(Vec<f64>, Vec<bool>)> {
    collect(items, std::convert::identity)
}

// A required projection consumes only the values. A miss retries the
// ordinary projection to diagnose invalid numbers before missing fields.
pub(crate) fn required<'a>(
    items: impl ExactSizeIterator<Item = Option<&'a str>>,
) -> Option<Vec<f64>> {
    required_with(items, number)
}

fn required_with<T>(
    items: impl ExactSizeIterator<Item = Option<T>>,
    parse: impl Fn(T) -> Option<(f64, bool)>,
) -> Option<Vec<f64>> {
    let mut values = Vec::with_capacity(items.len());
    for field in items {
        let Some((value, true)) = parse(field?) else {
            return Some(Vec::new());
        };
        values.push(value);
    }
    Some(values)
}

pub(in super::super) fn required_list(list: &List) -> Option<List> {
    if let Some((text, spans)) = list.delimited_spans() {
        return required_spans(text, spans);
    }
    if let Some((text, spans)) = list.field_spans() {
        return required_spans(text, spans);
    }
    required(list.slice().iter().map(|item| match item {
        Value::Text(s) => Some(s.as_ref()),
        _ => None,
    }))
    .map(List::floats)
}

fn required_spans(
    text: &str,
    spans: impl ExactSizeIterator<Item = std::ops::Range<usize>>,
) -> Option<List> {
    let parse = |span: std::ops::Range<usize>| {
        let n = span.len();
        if (2..=8).contains(&n) && span.end >= 8 {
            // One full read ending at the field boundary, even for
            // short fields. Leading bytes are masked before validation.
            let bytes = &text.as_bytes()[..span.end];
            let word = u64::from_be_bytes(*bytes.last_chunk()?);
            short::word(n, bytes[span.start], word)
                .map(|x| (x, true))
                .or_else(|| extended(&text[span]))
        } else {
            number(&text[span])
        }
    };
    #[cfg(target_arch = "x86_64")]
    if spans.len() >= 4 && std::is_x86_feature_detected!("avx2") {
        // SAFETY: AVX2 support was checked for this column.
        return Some(List::floats(unsafe { batch::convert(text, spans, parse) }));
    }
    required_with(spans.map(Some), parse).map(List::floats)
}

// Emit the mask in the consumer's representation. Discard both prefixes
// on a miss so the original Yulang loop handles full-width conversion
// and diagnoses the first invalid row.
fn collect<'a, B>(
    items: impl ExactSizeIterator<Item = Option<&'a str>>,
    bit: impl Fn(bool) -> B,
) -> Option<(Vec<f64>, Vec<B>)> {
    let mut values = Vec::with_capacity(items.len());
    let mut present = Vec::with_capacity(items.len());
    for field in items {
        let Some((value, found)) = number(field?) else {
            return Some((Vec::new(), Vec::new()));
        };
        values.push(value);
        present.push(bit(found));
    }
    Some((values, present))
}

// All accepted characters are ASCII, so byte counts agree with the
// length limit and fractional digit count in table.yu::decimal_parts.
#[inline(always)]
pub(crate) fn number(s: &str) -> Option<(f64, bool)> {
    if let Some(value) = short::parse(s.as_bytes()) {
        return Some((value, true));
    }
    extended(s)
}

#[cfg(target_arch = "x86_64")]
mod batch;
mod short;

#[inline(never)]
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
        assert!(short::parse(b"99999999").is_some());
        assert!(short::parse(b"100000000").is_none());
        for n in 1..=8 {
            for point in 0..=n {
                let mut bytes = [b'7'; 8];
                if point < n {
                    bytes[point] = b'.';
                }
                for i in 0..n {
                    let old = bytes[i];
                    for b in 0..=127 {
                        bytes[i] = b;
                        check(std::str::from_utf8(&bytes[..n]).unwrap());
                    }
                    bytes[i] = old;
                }
            }
        }
    }

    #[test]
    fn short_fields_keep_pair_order_and_round_once_for_every_decimal_position() {
        for digits in ["01234567", "91827364", "99999999", "00000000"] {
            for sign in ["", "-", "+"] {
                for n in 1..=8 - sign.len() {
                    for i in sign.len()..=sign.len() + n {
                        let mut s = format!("{sign}{}", &digits[..n]);
                        if i < s.len() {
                            s.replace_range(i..=i, ".");
                        }
                        let actual = short::parse(s.as_bytes()).map(f64::to_bits);
                        let expected = extended(&s).map(|(x, _)| x.to_bits());
                        assert_eq!(actual, expected, "{s:?}");
                    }
                }
            }
        }
    }

    #[test]
    fn required_mixes_signed_integers_decimals_and_extended_fields() {
        let fields = ["7", "-0", "+.01", "12345678", "-9.8125", "3.", "2.5e-5"];
        let parsed = required(fields.into_iter().map(Some)).unwrap();
        let expected = fields.map(|s| extended(s).unwrap().0.to_bits());
        assert!(parsed.into_iter().map(f64::to_bits).eq(expected));
        for missing in ["", "NA", "12..3"] {
            let items = ["-3", "5.25", missing, "9"];
            assert!(required(items.into_iter().map(Some)).unwrap().is_empty());
        }
    }

    #[test]
    fn shared_word_reads_mask_adjacent_cells_in_projected_columns() {
        let cases = [
            "-0",
            "12",
            "+.3",
            "4.50",
            "1.2345",
            "1234567",
            "-1234567",
            "1e-3",
            "2.",
            "3",
            "123456789",
        ];
        // Exercise both shared ASCII boundaries and general UTF-8 ranges.
        for prefix in ["!xyz99", "犬前"] {
            let mut input = "a,b\n".to_owned();
            for n in 0..512 {
                input.push_str(&format!("{prefix},{}\n", cases[n % cases.len()]));
            }
            let (sizes, cells) = List::table(&input.into(), ",").unwrap();
            let column = cells.project(&sizes, 1).unwrap();
            let parsed = required_list(&column).unwrap();
            let expected = cases
                .iter()
                .cycle()
                .take(512)
                .map(|s| Value::float(extended(s).unwrap().0))
                .collect::<Vec<_>>();
            assert_eq!(parsed.slice(), expected);
        }
        for bad in ["NA", "--7", ".+", "x.4", "1.e+"] {
            let (sizes, cells) =
                List::table(&format!("id,n\nprefix,12\nprefix,{bad}\n").into(), ",").unwrap();
            let column = cells.project(&sizes, 1).unwrap();
            assert_eq!(required_list(&column).unwrap().len(), 0);
        }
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
