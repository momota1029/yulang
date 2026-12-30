//! VM primitives for standard-library functions. A call writes scalars
//! or immutable lists, with one common slot kind per call. The Yulang
//! wrappers own the public option constructors and branch on success.
use super::{Slot, Value, choices::Choices, handlers::Kind, lists::List};
use crate::{interval::Base, recursive::branch::Union};
use num_bigint::BigInt;
use num_traits::Zero;
use std::sync::Arc;
use unicode_segmentation::{GraphemeCursor, UnicodeSegmentation};

#[cfg(feature = "syntax")]
pub(crate) mod columns;
mod fields;
mod positions;
pub(crate) use positions::Positions;

#[derive(Default)]
pub(crate) struct TextState {
    pub(crate) positions: Positions,
    #[cfg(feature = "syntax")]
    patterns: Vec<regex::Regex>,
}

#[cfg(feature = "syntax")]
mod float;
pub(crate) use float::Method as FloatMethod;
#[cfg(feature = "syntax")]
mod regular;
mod scalar;
#[cfg(feature = "syntax")]
pub(crate) use fields::{cells, length, partition, plain_edge, split_with, trim};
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
#[cfg_attr(
    all(feature = "syntax", feature = "pdf", not(target_family = "wasm")),
    derive(serde::Serialize, serde::Deserialize)
)]
pub(crate) struct Call {
    pub op: Op,
    pub args: [usize; 3],
    pub result: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(
    all(feature = "syntax", not(target_family = "wasm")),
    derive(serde::Serialize, serde::Deserialize)
)]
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
    // Private library operation. Keep existing serialized tags in place.
    GraphicWidth,
    #[cfg(feature = "syntax")]
    Regex(regular::Regular),
    #[cfg(feature = "syntax")]
    Cells,
    #[cfg(feature = "syntax")]
    Rows,
    #[cfg(feature = "syntax")]
    Project,
    #[cfg(feature = "syntax")]
    Levels,
    #[cfg(feature = "syntax")]
    Numbers,
    #[cfg(feature = "syntax")]
    Required,
    #[cfg(feature = "syntax")]
    ReferenceParts,
    #[cfg(feature = "syntax")]
    Float(float::Method),
}

impl Op {
    #[cfg(feature = "syntax")]
    pub(crate) fn is_float_method(name: &str) -> bool {
        float::Method::resolve(name).is_some()
    }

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
            #[cfg(feature = "syntax")]
            _ if let Some(leaf) = name.strip_prefix("float_") => {
                Self::Float(float::Method::resolve(leaf)?)
            }
            "str_decimal" => Self::Decimal,
            _ => return None,
        })
    }

    // A range and a nested list each use two physical input slots.
    #[cfg(feature = "syntax")]
    pub(crate) fn source_arity(self) -> usize {
        match self {
            Self::SliceRange | Self::Project => 2,
            _ => self.signature().0.len(),
        }
    }

    pub fn list_input(self, index: usize) -> bool {
        #[cfg(feature = "syntax")]
        if self == Self::Project {
            return index == 1 || index == 2;
        }
        #[cfg(feature = "syntax")]
        if matches!(self, Self::Levels | Self::Numbers | Self::Required) {
            return index == 0;
        }
        index == 0
            && matches!(
                self,
                Self::DecodeLossy | Self::Join | Self::Decimals | Self::LineBlock
            )
    }

    pub fn list_result(self) -> bool {
        #[cfg(feature = "syntax")]
        match self {
            Self::ReferenceRows
            | Self::ReferenceParts
            | Self::Cells
            | Self::Levels
            | Self::Numbers
            | Self::Required
            | Self::Rows
            | Self::Project => return true,
            Self::Regex(op) => return op.lists(),
            _ => (),
        }
        matches!(
            self,
            Self::Split | Self::Lines | Self::LineBlock | Self::Encode | Self::Decimals
        )
    }

    pub fn signature(self) -> (&'static [Base], &'static [Base]) {
        use Base::{Bool, Int, Str};
        match self {
            #[cfg(feature = "syntax")]
            Self::Regex(op) => op.signature(),
            #[cfg(feature = "syntax")]
            Self::Cells => (&[Str, Str], &[Str]),
            #[cfg(feature = "syntax")]
            Self::Rows => (&[Str, Str], &[Int, Str]),
            #[cfg(feature = "syntax")]
            Self::Project => (&[Int, Int, Str], &[Str]),
            #[cfg(feature = "syntax")]
            Self::Levels => (&[Str], &[Str, Int]),
            #[cfg(feature = "syntax")]
            Self::Numbers => (&[Str], &[Base::Float, Bool]),
            #[cfg(feature = "syntax")]
            Self::Required => (&[Str], &[Base::Float]),
            Self::Starts | Self::Ends => (&[Str, Str], &[Bool]),
            Self::DecodeLossy => (&[Int], &[Str]),
            Self::Length | Self::LineCount | Self::Encode | Self::Decimals | Self::GraphicWidth => {
                (&[Str], &[Int])
            }
            Self::Slice | Self::SliceRange => (&[Str, Int, Int], &[Str]),
            Self::SplitRange => (&[Str, Int, Int], &[Str, Str]),
            Self::LineBounds => (&[Str, Int], &[Int, Int]),
            Self::Lines => (&[Str], &[Str]),
            Self::LineBlock => (&[Str, Str], &[Str, Str]),
            Self::Trim | Self::TrimStart | Self::TrimEnd => (&[Str], &[Str]),
            Self::WordPrefix | Self::Repeat => (&[Str, Int], &[Str]),
            Self::LineExtent => (&[Str], &[Int, Int]),
            #[cfg(feature = "syntax")]
            Self::ReferenceRows | Self::ReferenceParts => (&[Str, Str], &[Str]),
            Self::Split | Self::Join => (&[Str, Str], &[Str]),
            Self::Partition => (&[Str, Str], &[Bool, Str, Str]),
            Self::IntDiv | Self::IntMod => (&[Int, Int], &[Int]),
            #[cfg(feature = "syntax")]
            Self::Float(method) => method.signature(),
            Self::Decimal => (&[Str], &[Bool, Int]),
        }
    }
}

// An invalid digit also rules out the arbitrary-precision parser.
// Overflow says nothing about the remaining bytes (FitSteps.reject_eq).
// Return the pair expected by str_decimal, or None to retry at full width.
pub(crate) fn decimal_word(s: &str) -> Option<(bool, i64)> {
    use std::num::IntErrorKind;
    if s.len() > 20 {
        return None;
    }
    match s.parse::<i64>() {
        Ok(n) => Some((true, n)),
        Err(e) if matches!(e.kind(), IntErrorKind::InvalidDigit | IntErrorKind::Empty) => {
            Some((false, 0))
        }
        Err(_) => None,
    }
}

fn short_decimal(s: &str) -> Option<(bool, BigInt)> {
    decimal_word(s).map(|(valid, n)| (valid, n.into()))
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

// Private to bundled Yulang programs. The column is all-or-nothing.
// Keep a single packed prefix until the word parser asks for a retry.
fn decimals(items: &[Value]) -> Option<List> {
    decimal_fields(items.iter().map(|v| match v {
        Value::Text(s) => Some(s.as_ref()),
        _ => None,
    }))
}

fn decimal_fields<'a>(mut fields: impl ExactSizeIterator<Item = Option<&'a str>>) -> Option<List> {
    let count = fields.len();
    let mut words = Vec::with_capacity(count);
    while let Some(item) = fields.next() {
        let s = item?;
        match decimal_word(s) {
            Some((true, n)) => words.push(n),
            Some((false, _)) => return Some(List::default()),
            None => {
                // The current field may overflow and still contain a bad
                // digit. Validate the whole field before widening the prefix.
                let Some(n) = long_decimal(s) else {
                    return Some(List::default());
                };
                let mut values = Vec::with_capacity(count);
                values.extend(words.into_iter().map(|x| Value::Num(x.into())));
                values.push(Value::Num(n));
                for item in fields {
                    let s = item?;
                    let n = match short_decimal(s) {
                        Some((valid, n)) => valid.then_some(n),
                        None => long_decimal(s),
                    };
                    let Some(n) = n else {
                        return Some(List::default());
                    };
                    values.push(Value::Num(n));
                }
                return Some(List::leaf(values));
            }
        }
    }
    Some(List::ints(words))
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
        text_state: &mut TextState,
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
        if matches!(self.op, Op::Slice | Op::SliceRange | Op::SplitRange) {
            return self.calculate_in(inputs, outputs, Some(text_state));
        }
        #[cfg(feature = "syntax")]
        if matches!(self.op, Op::Regex(_)) {
            return self.calculate_in(inputs, outputs, Some(text_state));
        }
        if let Some(memo) = memo {
            return memo.run(self, inputs, outputs);
        }
        self.calculate(inputs, outputs)
    }

    fn calculate(&self, inputs: &[Slot], outputs: &mut [Slot]) -> Computation {
        self.calculate_in(inputs, outputs, None)
    }

    fn calculate_in(
        &self,
        inputs: &[Slot],
        outputs: &mut [Slot],
        text_state: Option<&mut TextState>,
    ) -> Computation {
        let val = |k: usize| Some(&inputs.get(self.args[k])?.atom()?.value);
        let text = |k| match val(k)? {
            Value::Text(s) => Some(s),
            _ => None,
        };
        let mut put = |i: usize, slot| {
            let cell = outputs.get_mut(i)?;
            *cell = slot;
            Some(())
        };
        let result = match self.op {
            #[cfg(feature = "syntax")]
            Op::Regex(op) if op.lists() => {
                for (i, values) in op
                    .columns(text(0)?, text(1)?, text_state)?
                    .into_iter()
                    .enumerate()
                {
                    put(i, Slot::List(List::leaf(values)))?;
                }
                return Some(Ok(()));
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
            Op::ReferenceParts => {
                let pieces = references::parts::read(&text(0)?, &text(1)?);
                let items = pieces.into_iter().map(|s| Value::Text(s.into())).collect();
                put(0, Slot::List(List::leaf(items)))?;
                return Some(Ok(()));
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
            #[cfg(feature = "syntax")]
            Op::Rows => {
                let (widths, fields) = List::table(text(0)?, text(1)?).unwrap_or_default();
                put(0, Slot::List(widths))?;
                put(1, Slot::List(fields))?;
                return Some(Ok(()));
            }
            #[cfg(feature = "syntax")]
            Op::Project => {
                let (Value::Num(pos), Some(Slot::List(widths)), Some(Slot::List(fields))) =
                    (val(0)?, inputs.get(self.args[1]), inputs.get(self.args[2]))
                else {
                    return None;
                };
                let column = usize::try_from(pos)
                    .ok()
                    .and_then(|i| fields.project(widths, i));
                put(0, Slot::List(column.unwrap_or_default()))?;
                return Some(Ok(()));
            }
            #[cfg(feature = "syntax")]
            Op::Cells => {
                put(0, Slot::List(List::leaf(cells(text(0)?, text(1)?))))?;
                return Some(Ok(()));
            }
            #[cfg(feature = "syntax")]
            Op::Required => {
                let Slot::List(list) = inputs.get(self.args[0])? else {
                    return None;
                };
                put(0, Slot::List(columns::required_list(list)?))?;
                return Some(Ok(()));
            }
            #[cfg(feature = "syntax")]
            Op::Levels | Op::Numbers => {
                let Slot::List(list) = inputs.get(self.args[0])? else {
                    return None;
                };
                let (a, b) = self.op.project(list)?;
                put(0, Slot::List(a))?;
                put(1, Slot::List(b))?;
                return Some(Ok(()));
            }
            Op::Decimals => {
                let Slot::List(list) = inputs.get(self.args[0])? else {
                    return None;
                };
                let values = if let Some(words) = list.printed_words() {
                    words
                } else if let Some(fields) = list.fields() {
                    decimal_fields(fields.map(Some))?
                } else {
                    decimals(list.slice())?
                };
                put(0, Slot::List(values))?;
                return Some(Ok(()));
            }
            op => match op.scalar(val, |i, v| put(i, Slot::scalar(v)), text_state)? {
                Ok(v) => v,
                Err(message) => return abort(message),
            },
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
    // Only CR LF joins adjacent ASCII bytes. Check the boundary
    // after the prefix too: a combining mark may follow ordinary ASCII.
    let prefix = s.as_bytes().get(..hi)?;
    if prefix.is_ascii() && !prefix.contains(&b'\r') && fields::plain_edge(s, hi) {
        return Some((lo, hi));
    }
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
            scalar.execute(
                &mut cells,
                &mut Choices::default(),
                None,
                &mut TextState::default()
            ),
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
            scalar.execute(
                &mut cells,
                &mut Choices::default(),
                Some(&mut memo),
                &mut TextState::default()
            ),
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

#[test]
fn decimal_columns_preserve_order_across_a_late_wide_value_and_stop_at_the_first_error() {
    let texts = ["+000", "9223372036854775807", "-9223372036854775808", "-23"];
    let expected = [0, i64::MAX, i64::MIN, -23].map(|x| Value::Num(x.into()));
    let words = decimal_fields(texts.into_iter().map(Some)).unwrap();
    assert_eq!(words.slice(), expected);
    for wide in [
        "9223372036854775808",
        "-9223372036854775809",
        "+00000000000000000000000001",
    ] {
        for i in 0..=texts.len() {
            let mut input: Vec<_> = texts.into_iter().map(Some).collect();
            input.insert(i, Some(wide));
            let mut full = expected.to_vec();
            full.insert(i, Value::Num(long_decimal(wide).unwrap()));
            assert_eq!(decimal_fields(input.iter().copied()).unwrap().slice(), full);
            input.extend([Some("9999999999999999999z"), None]);
            assert_eq!(decimal_fields(input.into_iter()).unwrap().len(), 0);
        }
    }
    assert!(decimal_fields([Some("4"), None, Some("z")].into_iter()).is_none());
    assert_eq!(
        decimal_fields([Some("z"), None].into_iter()).unwrap().len(),
        0
    );
}
