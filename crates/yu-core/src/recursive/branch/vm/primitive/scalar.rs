//! Scalar primitives shared by both calling conventions. Arguments
//! are borrowed. Only results after the first use the auxiliary sink.
use super::*;

impl Op {
    pub(crate) fn scalar<'a>(
        self,
        val: impl Fn(usize) -> Option<&'a Value>,
        mut put: impl FnMut(usize, Value) -> Option<()>,
        text_state: Option<&mut TextState>,
    ) -> Option<Result<Value, &'static str>> {
        let text = |k| match val(k)? {
            Value::Text(s) => Some(s),
            _ => None,
        };
        let index = |k| match val(k)? {
            Value::Num(n) => usize::try_from(n).ok(),
            _ => None,
        };
        let result = match self {
            #[cfg(feature = "syntax")]
            Op::Regex(op) if !op.lists() => {
                let replacement = if op == regular::Regular::Replace {
                    Some(text(2)?.as_ref())
                } else {
                    None
                };
                op.scalar(text(0)?, text(1)?, replacement, text_state, put)?
            }
            #[cfg(feature = "syntax")]
            Op::Float(method) => Value::float(method.run(|i| val(i)?.real())?),
            Op::IntDiv | Op::IntMod => {
                let (Value::Num(x), Value::Num(y)) = (val(0)?, val(1)?) else {
                    return None;
                };
                if y.is_zero() {
                    return Some(Err("division by zero"));
                }
                Value::Num(if self == Op::IntDiv { x / y } else { x % y })
            }
            Op::Length => Value::Num(fields::length(text(0)?).into()),
            // FastqRecords.graphic_iff. Scan borrowed UTF-8 bytes without
            // constructing an integer list for each sequence or score line.
            Op::GraphicWidth => {
                let s = text(0)?;
                Value::Num(if s.as_bytes().iter().all(u8::is_ascii_graphic) {
                    s.len().into()
                } else {
                    (-1).into()
                })
            }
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
                    return Some(Err("string range out of bounds"));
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
                put(1, Value::Num(tail.into()))?;
                Value::Num(lines.into())
            }
            Op::Trim | Op::TrimStart | Op::TrimEnd => {
                let s = text(0)?;
                let t = fields::trim(s, self);
                Value::Text(if t.len() == s.len() {
                    s.clone()
                } else {
                    t.into()
                })
            }
            Op::LineCount => Value::Num(List::line_count(text(0)?).into()),
            Op::LineBounds => {
                let s = text(0)?;
                let Some((start, end)) = index(1).and_then(|line| match text_state {
                    Some(state) => state.positions.line(s, line),
                    None => line_bounds(s, line),
                }) else {
                    return Some(Err("string range out of bounds"));
                };
                put(1, Value::Num(end.into()))?;
                Value::Num(start.into())
            }
            Op::Slice | Op::SliceRange | Op::SplitRange => {
                let s = text(0)?;
                let range = index(1)
                    .zip(index(2))
                    .and_then(|(lo, hi)| match text_state {
                        Some(state) => state.positions.slice(s, lo, hi),
                        None => slice(s, lo, hi),
                    });
                let Some((start, stop)) = range else {
                    return Some(Err("string range out of bounds"));
                };
                if self == Op::SplitRange {
                    put(1, Value::Text(s[stop..].into()))?;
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
                        return Some(Err("string too large"));
                    };
                    if out.try_reserve_exact(size).is_err() {
                        return Some(Err("string too large"));
                    }
                    for _ in 0..n {
                        out.push_str(s);
                    }
                }
                Value::Text(out.into())
            }
            Op::Partition => {
                let (s, sep) = (text(0)?, text(1)?);
                let parts = fields::partition(s, sep);
                let (left, right) = match parts {
                    Some((left, right)) => (Arc::from(left), Arc::from(right)),
                    None => (Arc::default(), Arc::default()),
                };
                put(1, Value::Text(left))?;
                put(2, Value::Text(right))?;
                Value::Bit(parts.is_some())
            }
            Op::Decimal => {
                let n = long_decimal(text(0)?);
                let ok = n.is_some();
                put(1, Value::Num(n.unwrap_or_default()))?;
                Value::Bit(ok)
            }
            _ => return None,
        };
        Some(Ok(result))
    }
}
