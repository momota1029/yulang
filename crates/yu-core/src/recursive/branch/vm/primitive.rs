//! VM primitives for standard-library functions. A call writes scalars
//! or immutable lists, with one common slot kind per call. The Yulang
//! wrappers own the public option constructors and branch on success.
use super::{Slot, Value, choices::Choices, handlers::Kind, lists::List};
use crate::{interval::Base, recursive::branch::Union};
use num_bigint::BigInt;
use num_traits::Zero;
use std::sync::Arc;
use unicode_segmentation::{GraphemeCursor, UnicodeSegmentation};

mod fields;
#[cfg(feature = "cps-experiment")]
pub(crate) use fields::length;
mod memo;
#[cfg(feature = "syntax")]
mod references;
pub(crate) use memo::Memo;

// Keep the ordinary success path small. Only an abort can carry a span,
// paired with the exact immutable text consumed by the decoder.
type Computation = Option<Result<(), Box<Failure>>>;

#[derive(Debug, PartialEq, Eq)]
pub(super) struct Failure {
    pub message: Arc<str>,
    pub resource: Option<(Arc<str>, Arc<str>, std::ops::Range<usize>)>,
}

fn abort(message: &str) -> Computation {
    Some(Err(Box::new(Failure {
        message: message.into(),
        resource: None,
    })))
}

#[derive(Clone)]
pub(crate) struct Call {
    pub op: Op,
    pub args: [usize; 3],
    pub result: usize,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum Op {
    Length,
    Slice,
    Trim,
    TrimStart,
    TrimEnd,
    WordPrefix,
    LineExtent,
    LineCount,
    LineBounds,
    Lines,
    LineBlock,
    SliceRange,
    SplitRange,
    Repeat,
    Join,
    Starts,
    Ends,
    Split,
    Partition,
    Decimal,
    Decimals,
    #[cfg(feature = "syntax")]
    ReferenceRows,
    Encode,
    DecodeLossy,
    IntDiv,
    IntMod,
}

impl Op {
    pub fn resolve(name: &str) -> Option<Self> {
        Some(match name {
            "str_len" => Self::Length,
            "str_index_range_raw" => Self::Slice,
            "str_trim" => Self::Trim,
            "str_trim_start" => Self::TrimStart,
            "str_trim_end" => Self::TrimEnd,
            "str_word_prefix_at" => Self::WordPrefix,
            "str_line_extent" => Self::LineExtent,
            "str_line_count" => Self::LineCount,
            "str_line_bounds" => Self::LineBounds,
            "str_lines" => Self::Lines,
            "str_index_range" => Self::SliceRange,
            "str_starts_with" => Self::Starts,
            "str_ends_with" => Self::Ends,
            "str_join" => Self::Join,
            "str_repeat" => Self::Repeat,
            "str_split" => Self::Split,
            "str_partition" => Self::Partition,
            "string_to_bytes" => Self::Encode,
            "bytes_to_utf8_lossy" => Self::DecodeLossy,
            "int_div" => Self::IntDiv,
            "int_mod" => Self::IntMod,
            "str_decimal" => Self::Decimal,
            _ => return None,
        })
    }

    pub fn list_input(self, index: usize) -> bool {
        index == 0
            && matches!(
                self,
                Self::DecodeLossy | Self::Join | Self::Decimals | Self::LineBlock
            )
    }

    pub fn list_result(self) -> bool {
        #[cfg(feature = "syntax")]
        if self == Self::ReferenceRows {
            return true;
        }
        matches!(
            self,
            Self::Split | Self::Lines | Self::LineBlock | Self::Encode | Self::Decimals
        )
    }

    pub fn signature(self) -> (&'static [Base], &'static [Base]) {
        use Base::{Bool, Int, Str};
        match self {
            Self::Starts | Self::Ends => (&[Str, Str], &[Bool]),
            Self::DecodeLossy => (&[Int], &[Str]),
            Self::Length | Self::LineCount | Self::Encode | Self::Decimals => (&[Str], &[Int]),
            Self::Slice | Self::SliceRange => (&[Str, Int, Int], &[Str]),
            Self::SplitRange => (&[Str, Int, Int], &[Str, Str]),
            Self::LineBounds => (&[Str, Int], &[Int, Int]),
            Self::Lines => (&[Str], &[Str]),
            Self::LineBlock => (&[Str, Str], &[Str, Str]),
            Self::Trim | Self::TrimStart | Self::TrimEnd => (&[Str], &[Str]),
            Self::WordPrefix | Self::Repeat => (&[Str, Int], &[Str]),
            Self::LineExtent => (&[Str], &[Int, Int]),
            #[cfg(feature = "syntax")]
            Self::ReferenceRows => (&[Str, Str], &[Str]),
            Self::Split | Self::Join => (&[Str, Str], &[Str]),
            Self::Partition => (&[Str, Str], &[Bool, Str, Str]),
            Self::IntDiv | Self::IntMod => (&[Int, Int], &[Int]),
            Self::Decimal => (&[Str], &[Bool, Int]),
        }
    }
}

// An invalid digit also rules out the arbitrary-precision parser.
// Overflow says nothing about the remaining bytes (FitSteps.reject_eq).
// Return the pair expected by str_decimal, or None to retry at full width.
fn short_decimal(s: &str) -> Option<(bool, BigInt)> {
    use std::num::IntErrorKind;
    if s.len() > 20 {
        return None;
    }
    match s.parse::<i64>() {
        Ok(n) => Some((true, n.into())),
        Err(e) if matches!(e.kind(), IntErrorKind::InvalidDigit | IntErrorKind::Empty) => {
            Some((false, BigInt::zero()))
        }
        Err(_) => None,
    }
}

fn long_decimal(s: &str) -> Option<BigInt> {
    // BigInt also accepts underscores. Yulang2 digit_value only accepts
    // ASCII digits with one optional leading sign.
    let digits = s.strip_prefix(['+', '-']).unwrap_or(s);
    if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    s.parse().ok()
}

// Private to bundled Yulang programs. An invalid field discards the
// entire prefix. The caller checks the length and owns the diagnostic.
fn decimals(items: &[Value]) -> Option<List> {
    let mut values = Vec::with_capacity(items.len());
    for item in items {
        let Value::Text(s) = item else { return None };
        let n = match short_decimal(s) {
            Some((valid, n)) => valid.then_some(n),
            None => long_decimal(s),
        };
        let Some(n) = n else {
            return Some(List::default());
        };
        values.push(Value::Num(n));
    }
    Some(List::leaf(values))
}

impl Call {
    pub(super) fn valid(
        &self,
        mask: &impl Fn(usize) -> Option<Union>,
        kind: &impl Fn(usize) -> Kind,
    ) -> bool {
        let (inputs, outputs) = self.op.signature();
        let result_kind = if self.op.list_result() {
            Kind::List
        } else {
            Kind::Scalar
        };
        inputs
            .iter()
            .zip(self.args)
            .enumerate()
            .all(|(k, (&ty, i))| {
                let input_kind = if self.op.list_input(k) {
                    Kind::List
                } else {
                    Kind::Scalar
                };
                i < self.result
                    && kind(i) == input_kind
                    && mask(i).is_some_and(|m| m.subset(Union::atom(ty)))
            })
            && outputs.iter().enumerate().all(|(offset, &ty)| {
                let slot = self.result + offset;
                kind(slot) == result_kind && mask(slot).is_some_and(|m| Union::atom(ty).subset(m))
            })
    }

    pub(super) fn execute(
        &self,
        cells: &mut [Slot],
        choices: &mut Choices,
        memo: Option<&mut Memo>,
    ) -> Computation {
        let end = self.result.checked_add(self.op.signature().1.len())?;
        let cells = cells.get_mut(..end)?;
        choices.before_writes(cells, self.result..end);
        let (inputs, outputs) = cells.split_at_mut_checked(self.result)?;
        // Most decimal fields are short. Resolve both integers and
        // definite mismatches (such as a decimal point) without hashing.
        if self.op == Op::Decimal
            && let Value::Text(text) = &inputs.get(self.args[0])?.atom()?.value
            && let Some((valid, n)) = short_decimal(text)
        {
            outputs[0] = Slot::scalar(Value::Bit(valid));
            outputs[1] = Slot::scalar(Value::Num(n));
            return Some(Ok(()));
        }
        if let Some(memo) = memo {
            return memo.run(self, inputs, outputs);
        }
        self.calculate(inputs, outputs)
    }

    fn calculate(&self, inputs: &[Slot], outputs: &mut [Slot]) -> Computation {
        let val = |k: usize| Some(&inputs.get(self.args[k])?.atom()?.value);
        let text = |k| match val(k)? {
            Value::Text(s) => Some(s),
            _ => None,
        };
        let index = |k| match val(k)? {
            Value::Num(n) => usize::try_from(n).ok(),
            _ => None,
        };
        let mut put = |i: usize, slot| {
            let cell = outputs.get_mut(i)?;
            *cell = slot;
            Some(())
        };
        let result = match self.op {
            Op::IntDiv | Op::IntMod => {
                let (Value::Num(x), Value::Num(y)) = (val(0)?, val(1)?) else {
                    return None;
                };
                if y.is_zero() {
                    return abort("division by zero");
                }
                Value::Num(if self.op == Op::IntDiv { x / y } else { x % y })
            }
            Op::Encode => {
                let bytes = text(0)?.bytes().map(|b| Value::Num(b.into())).collect();
                put(0, Slot::List(List::leaf(bytes)))?;
                return Some(Ok(()));
            }
            Op::DecodeLossy => {
                let Slot::List(list) = inputs.get(self.args[0])? else {
                    return None;
                };
                let bytes = list.slice();
                let mut buf = Vec::with_capacity(bytes.len());
                for byte in bytes {
                    let Value::Num(n) = byte else {
                        return None;
                    };
                    let Ok(b) = u8::try_from(n) else {
                        return abort("byte out of range");
                    };
                    buf.push(b);
                }
                Value::Text(String::from_utf8_lossy(&buf).as_ref().into())
            }
            Op::Length => Value::Num(fields::length(text(0)?).into()),
            Op::Starts => {
                let (s, prefix) = (text(0)?, text(1)?);
                Value::Bit(s.starts_with(&**prefix) && boundary(s, prefix.len()))
            }
            Op::Ends => {
                let (s, suffix) = (text(0)?, text(1)?);
                Value::Bit(s.ends_with(&**suffix) && boundary(s, s.len() - suffix.len()))
            }
            Op::WordPrefix => {
                let s = text(0)?;
                let Some(at) = index(1) else {
                    return abort("string range out of bounds");
                };
                let suffix = s
                    .grapheme_indices(true)
                    .nth(at)
                    .map_or("", |(i, _)| &s[i..]);
                Value::Text(crate::recursive::branch::recognizer::word_prefix(suffix).into())
            }
            Op::LineExtent => {
                let mut lines = 0usize;
                let mut tail = 0usize;
                for cluster in text(0)?.graphemes(true) {
                    if matches!(cluster, "\n" | "\r" | "\r\n") {
                        lines += 1;
                        tail = 0;
                    } else {
                        tail += 1;
                    }
                }
                put(1, Slot::scalar(Value::Num(tail.into())))?;
                Value::Num(lines.into())
            }
            Op::Trim | Op::TrimStart | Op::TrimEnd => {
                let s = text(0)?;
                let t = fields::trim(s, self.op);
                Value::Text(if t.len() == s.len() {
                    s.clone()
                } else {
                    t.into()
                })
            }
            Op::LineCount => Value::Num(List::line_count(text(0)?).into()),
            Op::LineBounds => {
                let s = text(0)?;
                let Some((start, end)) = index(1).and_then(|line| line_bounds(s, line)) else {
                    return abort("string range out of bounds");
                };
                put(1, Slot::scalar(Value::Num(end.into())))?;
                Value::Num(start.into())
            }
            Op::LineBlock => {
                let Slot::List(pending) = inputs.get(self.args[0])? else {
                    return None;
                };
                let (rows, rest) = pending.line_block(text(1)?)?;
                put(0, Slot::List(rows))?;
                put(1, Slot::List(rest))?;
                return Some(Ok(()));
            }
            Op::Lines => {
                put(0, Slot::List(List::lines(text(0)?.clone())))?;
                return Some(Ok(()));
            }
            Op::Slice | Op::SliceRange | Op::SplitRange => {
                let s = text(0)?;
                let range = index(1).zip(index(2)).and_then(|(lo, hi)| slice(s, lo, hi));
                let Some((start, stop)) = range else {
                    return abort("string range out of bounds");
                };
                if self.op == Op::SplitRange {
                    put(1, Slot::scalar(Value::Text(s[stop..].into())))?;
                    Value::Text(s[..start].into())
                } else {
                    Value::Text(s[start..stop].into())
                }
            }
            Op::Repeat => {
                let s = text(0)?;
                let Value::Num(count) = val(1)? else {
                    return None;
                };
                let mut out = String::new();
                if !s.is_empty() && count.sign() == num_bigint::Sign::Plus {
                    let Some((n, size)) = index(1).and_then(|n| Some((n, n.checked_mul(s.len())?)))
                    else {
                        return abort("string too large");
                    };
                    if out.try_reserve_exact(size).is_err() {
                        return abort("string too large");
                    }
                    for _ in 0..n {
                        out.push_str(s);
                    }
                }
                Value::Text(out.into())
            }
            Op::Join => {
                let Slot::List(items) = inputs.get(self.args[0])? else {
                    return None;
                };
                let sep = text(1)?;
                let mut out = String::new();
                for (i, v) in items.slice().iter().enumerate() {
                    let Value::Text(item) = v else {
                        return None;
                    };
                    if i != 0 {
                        out.push_str(sep);
                    }
                    out.push_str(item);
                }
                Value::Text(out.into())
            }
            #[cfg(feature = "syntax")]
            Op::ReferenceRows => {
                let (path, source) = (text(0)?, text(1)?);
                let items = match references::rows(path, source) {
                    Ok(rows) => rows.into_iter().map(|s| Value::Text(s.into())).collect(),
                    Err(e) => {
                        return Some(Err(Box::new(Failure {
                            message: e.message.into(),
                            resource: e.span.map(|range| (path.clone(), source.clone(), range)),
                        })));
                    }
                };
                put(0, Slot::List(List::leaf(items)))?;
                return Some(Ok(()));
            }
            Op::Split => {
                put(0, Slot::List(fields::split(text(0)?, text(1)?)))?;
                return Some(Ok(()));
            }
            Op::Partition => {
                let (s, sep) = (text(0)?, text(1)?);
                let at = fields::first(s, sep);
                let (left, right) = match at {
                    Some(i) => (Arc::from(&s[..i]), Arc::from(&s[i + sep.len()..])),
                    None => (Arc::default(), Arc::default()),
                };
                put(1, Slot::scalar(Value::Text(left)))?;
                put(2, Slot::scalar(Value::Text(right)))?;
                Value::Bit(at.is_some())
            }
            Op::Decimals => {
                let Slot::List(list) = inputs.get(self.args[0])? else {
                    return None;
                };
                put(0, Slot::List(decimals(list.slice())?))?;
                return Some(Ok(()));
            }
            Op::Decimal => {
                let n = long_decimal(text(0)?);
                let ok = n.is_some();
                put(1, Slot::scalar(Value::Num(n.unwrap_or_default())))?;
                Value::Bit(ok)
            }
        };
        put(0, Slot::scalar(result))?;
        Some(Ok(()))
    }
}

// String indices count extended grapheme clusters. A byte substring
// starting or ending inside one cluster is not a matched separator.
fn boundary(s: &str, offset: usize) -> bool {
    GraphemeCursor::new(offset, s.len(), true).is_boundary(s, 0) == Ok(true)
}

fn matches_at_boundaries<'a>(s: &'a str, needle: &'a str) -> impl Iterator<Item = usize> + 'a {
    s.grapheme_indices(true).filter_map(move |(at, _)| {
        (s[at..].starts_with(needle) && boundary(s, at + needle.len())).then_some(at)
    })
}

// main:crates/evidence-vm/src/runtime/text.rs. The position after
// the final line is a valid empty slice, including in an empty string.
fn line_bounds(s: &str, mut line: usize) -> Option<(usize, usize)> {
    let (mut start, mut end) = (0, 0);
    for grapheme in s.graphemes(true) {
        end += 1;
        if grapheme.ends_with('\n') {
            if line == 0 {
                return Some((start, end));
            }
            line -= 1;
            start = end;
        }
    }
    match line {
        0 => Some((start, end)),
        1 => Some((end, end)),
        _ => None,
    }
}

pub(crate) fn slice(s: &str, lo: usize, hi: usize) -> Option<(usize, usize)> {
    let width = hi.checked_sub(lo)?;
    let mut edges = s.grapheme_indices(true).map(|(i, _)| i).chain([s.len()]);
    let start = edges.nth(lo)?;
    let end = if width == 0 {
        start
    } else {
        edges.nth(width - 1)?
    };
    Some((start, end))
}

#[cfg(test)]
#[test]
fn decimal_batch_matches_scalar_calls_and_discards_a_partial_result() {
    let scalar = Call {
        op: Op::Decimal,
        args: [0; 3],
        result: 1,
    };
    let mut raw = Vec::new();
    let mut expected = Vec::new();
    for text in [
        "0",
        "+00012",
        "-42",
        "9223372036854775807",
        "-9223372036854775808",
        "9223372036854775808",
        "-9223372036854775809",
        "+00000000000000000000000001",
        "1234567890123456789012345678901234567890",
    ] {
        let value = Value::Text(text.into());
        let mut cells = [
            Slot::scalar(value.clone()),
            Slot::scalar(Value::Bit(false)),
            Slot::scalar(Value::Bit(false)),
        ];
        assert!(matches!(
            scalar.execute(&mut cells, &mut Choices::default(), None),
            Some(Ok(()))
        ));
        assert_eq!(cells[1].atom().unwrap().value, Value::Bit(true));
        raw.push(value);
        expected.push(cells[2].atom().unwrap().value.clone());
    }
    assert_eq!(decimals(&raw).unwrap().slice(), expected);
    for text in [
        "",
        "+",
        "-",
        "1_0",
        "３",
        " 3",
        "4x",
        "0000000000000000000001_",
    ] {
        for i in [0, raw.len() / 2, raw.len()] {
            let mut invalid = raw.clone();
            invalid.insert(i, Value::Text(text.into()));
            assert!(decimals(&invalid).unwrap().slice().is_empty());
        }
    }
}

#[cfg(test)]
#[test]
fn short_decimal_replies_match_full_width_even_with_memoization() {
    let scalar = Call {
        op: Op::Decimal,
        args: [0; 3],
        result: 1,
    };
    let mut memo = Memo::default();
    let mut check = |s: &str| {
        let expected = long_decimal(s);
        let (valid, number) = (expected.is_some(), expected.unwrap_or_default());
        if let Some(pair) = short_decimal(s) {
            assert_eq!(pair, (valid, number.clone()), "{s:?}");
        }
        let mut cells = [
            Slot::scalar(Value::Text(s.into())),
            Slot::scalar(Value::Bit(!valid)),
            Slot::scalar(Value::Num(99.into())),
        ];
        assert!(matches!(
            scalar.execute(&mut cells, &mut Choices::default(), Some(&mut memo)),
            Some(Ok(()))
        ));
        assert_eq!(cells[1].atom().unwrap().value, Value::Bit(valid), "{s:?}");
        assert_eq!(cells[2].atom().unwrap().value, Value::Num(number), "{s:?}");
    };
    for prefix in ["", "+", "-", "1", "+01", "-01", "9223372036854775808"] {
        check(prefix);
        for c in 0..=127u8 {
            check(&format!("{prefix}{}", char::from(c)));
        }
    }
    for s in [
        "-0.005",
        "３",
        "1\u{301}",
        "-9223372036854775808",
        "-9223372036854775809",
        "000000000000000000001",
    ] {
        check(s);
    }
    assert_eq!(short_decimal("0.000000"), Some((false, 0.into())));
    assert_eq!(short_decimal("9223372036854775808"), None);
}
