//! Lower interpolation markers once for both expression compilers.
use super::Node;
use crate::recursive::branch::format::{Align, Format, Kind};

pub(super) type Chunk = super::message::Part<(Node, Option<Format>)>;

pub(super) fn parts(n: &Node) -> Result<Vec<Chunk>, Node> {
    // Projected heading titles use their own token to keep byte positions
    // while the identifier, code spans and link addresses stay literal.
    if let Some(title) = n.first_child_or_token().and_then(|p| p.into_token())
        && title.kind() == yu_syntax::SyntaxKind::YmText
    {
        let value = super::yumark::prose(title.text());
        return Ok(vec![Chunk::Text(value.as_ref().into())]);
    }
    super::message::with_escapes(n, field, escape)
}

/// Decode the same literal escapes in expressions and static tokens.
pub(super) fn escape(node: &Node) -> Option<char> {
    match node.to_string().as_str() {
        "\\0" => return Some('\0'),
        "\\n" => return Some('\n'),
        "\\r" => return Some('\r'),
        "\\t" => return Some('\t'),
        "\\\"" => return Some('"'),
        "\\\\" => return Some('\\'),
        _ => {}
    }
    unicode_escape(&node.green())
}

pub(super) fn unicode_escape(node: &rowan::GreenNodeData) -> Option<char> {
    use yu_syntax::SyntaxKind as K;
    // Only a complete Unicode escape in the lossless tree is valid.
    let mut parts = node.children();
    let lead = parts.next()?.into_token()?;
    let start = parts.next()?.into_token()?;
    let hex = parts.next()?.into_token()?;
    let end = parts.next()?.into_token()?;
    if lead.kind() != K::StringEscapeLead.into()
        || start.kind() != K::StringEscapeUnicodeStart.into()
        || hex.kind() != K::StringEscapeUnicodeHex.into()
        || end.kind() != K::StringEscapeUnicodeEnd.into()
        || parts.next().is_some()
    {
        return None;
    }
    char::from_u32(u32::from_str_radix(hex.text(), 16).ok()?)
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
