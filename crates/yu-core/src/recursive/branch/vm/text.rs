//! Fresh.Interval.UnionFlow.binary and showValue. Text append preserves
//! leaf order. Only a direct scalar display can contribute a non-text leaf.
use super::super::Op;
use super::{I, Value};
use std::fmt::Write;

pub(super) fn join<'a>(code: &'a [I], read: impl Fn(&'a I) -> Option<&'a Value>) -> Option<Value> {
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
    let mut out = String::new();
    out.try_reserve(bytes).ok()?;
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
    Some(Value::Text(out.into()))
}
