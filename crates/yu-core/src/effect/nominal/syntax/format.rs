//! Lower interpolation markers once for both expression compilers.
use super::Node;
use crate::recursive::branch::format::{Align, Format, Kind};

pub(super) type Chunk = super::message::Part<(Node, Option<Format>)>;

pub(super) fn parts(n: &Node) -> Result<Vec<Chunk>, Node> {
    super::message::with_escapes(n, field, escape)
}

/// Decode the same literal escapes in expressions and static tokens.
pub(super) fn escape(s: &str) -> Option<&'static str> {
    Some(match s {
        "\\0" => "\0",
        "\\n" => "\n",
        "\\r" => "\r",
        "\\t" => "\t",
        "\\\"" => "\"",
        "\\\\" => "\\",
        _ => return None,
    })
}

pub(super) fn field(expr: Node, marker: Option<String>) -> Result<(Node, Option<Format>), Node> {
    let spec = match marker {
        Some(text) => Some(parse_format(&text).ok_or_else(|| expr.clone())?),
        None => None,
    };
    Ok((expr, spec))
}

// §3.1. Consume markers in grammar order. Only a scalar followed by
// an alignment marker denotes fill, so a zero in "0>8" is not a flag.
fn parse_format(text: &str) -> Option<Format> {
    let alignment = |ch| match ch {
        '<' => Some(Align::Left),
        '^' => Some(Align::Center),
        '>' => Some(Align::Right),
        _ => None,
    };
    let mut spec = Format::default();
    let mut chars = text.chars();
    let first = chars.next()?;
    let mut rest = text;
    if let Some(align) = chars.clone().next().and_then(alignment) {
        spec.fill = Some(first);
        spec.align = align;
        chars.next();
        rest = chars.as_str();
    } else if let Some(align) = alignment(first) {
        spec.align = align;
        rest = chars.as_str();
    }
    spec.plus = rest.starts_with('+');
    rest = rest.strip_prefix(['+', '-']).unwrap_or(rest);
    spec.alternate = rest.starts_with('#');
    rest = rest.strip_prefix('#').unwrap_or(rest);
    spec.zero = rest.starts_with('0');
    rest = rest.strip_prefix('0').unwrap_or(rest);
    let digits = |s: &str| {
        s.as_bytes()
            .iter()
            .take_while(|b| b.is_ascii_digit())
            .count()
    };
    let n = digits(rest);
    if n > 0 {
        spec.width = rest[..n].parse().ok()?;
        rest = &rest[n..];
    }
    if let Some(precision) = rest.strip_prefix('.') {
        let n = digits(precision);
        spec.precision = Some(precision[..n].parse().ok()?);
        rest = &precision[n..];
    }
    spec.kind = match rest {
        "" => Kind::Display,
        "?" => Kind::Debug,
        "x" => Kind::Lower,
        "X" => Kind::Upper,
        _ => return None,
    };
    Some(spec)
}
