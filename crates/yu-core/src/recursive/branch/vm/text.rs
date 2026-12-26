//! Fresh.Interval.UnionFlow.binary and showValue. Text append preserves
//! leaf order. Only a direct scalar display can contribute a non-text leaf.
use super::super::Op;
use super::{I, Value};
use std::fmt::Write;

pub(super) fn append(scratch: &mut String, a: &Value, b: &Value) -> Option<Value> {
    let (Value::Text(a), Value::Text(b)) = (a, b) else {
        return None;
    };
    render(scratch, a.len().checked_add(b.len())?, |out| {
        out.push_str(a);
        out.push_str(b);
        Some(())
    })
}

pub(super) fn join<'a>(
    scratch: &mut String,
    code: &'a [I],
    read: impl Fn(&'a I) -> Option<&'a Value>,
) -> Option<Value> {
    // Check the whole postfix expression before allocating or formatting.
    // Each live operand is text, so a depth counter suffices.
    let mut depth = 0usize;
    let mut bytes = 0usize;
    let mut ops = code.iter().peekable();
    while let Some(op) = ops.next() {
        if matches!(op, I::Op(Op::Append)) {
            if depth < 2 {
                return None;
            }
            depth -= 1;
            continue;
        }
        let value = read(op)?;
        let display = ops.next_if(|next| matches!(next, I::Display)).is_some();
        bytes = bytes.checked_add(match value {
            Value::Text(s) => s.len(),
            _ if display => 8, // Estimate short fields without formatting them twice.
            _ => return None,
        })?;
        depth += 1;
    }
    if depth != 1 {
        return None;
    }

    // Reborrow the same literals and captures from the immutable frame.
    render(scratch, bytes, |out| {
        for op in code {
            if matches!(op, I::Op(Op::Append) | I::Display) {
                continue;
            }
            match read(op)? {
                Value::Text(s) => out.push_str(s),
                // Small counts can write straight into the existing buffer.
                Value::Num(n) if let Ok(word) = i64::try_from(n) => write!(out, "{word}").ok()?,
                value => write!(out, "{value}").ok()?,
            }
        }
        Some(())
    })
}

// A published value owns its text, including across rollback and resumption.
// Keep only the temporary formatting buffer, bounded for long-running scripts.
fn render(
    out: &mut String,
    bytes: usize,
    fill: impl FnOnce(&mut String) -> Option<()>,
) -> Option<Value> {
    out.clear();
    out.try_reserve(bytes).ok()?;
    let value = fill(out).map(|()| Value::Text(out.as_str().into()));
    if out.capacity() > 16 * 1024 {
        *out = String::new();
    }
    value
}
