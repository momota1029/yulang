//! A remote library is one lexical item only at a declaration or embed head.
//! Its CST and header projection retain each slash, as in an ordinary route.
use super::*;
use crate::lexical::current_item::current_item_with_leading;

pub(super) fn first(
    mut i: SyntaxIn,
    origin: &mut usize,
    line: &mut LineEntry,
    fence: Option<&FenceBoundary>,
) -> Item {
    let before = i.remainder().len();
    let CurrentItem {
        item,
        next_line_entry,
    } = i
        .token(|lex| {
            current_item_with_leading(lex, *origin, *line, fence, |mut i, leading, _, _, _| {
                if !leading.contains_line_break()
                    && let Some(library) = prefix(i.remainder())
                {
                    // The accepted prefix is ASCII and cannot contain trivia.
                    for _ in 0..library.len() {
                        i.next()?;
                    }
                    return Some(AcceptedPayload {
                        payload: CurrentPayload::Token(Token {
                            kind: TokenKind::Identifier,
                            text: library.into(),
                        }),
                        next_line_entry: LineEntry::InLine,
                    });
                }
                scan_use_payload(i)
            })
        })
        .expect("Use scanning is total");
    *origin += before - i.remainder().len();
    *line = next_line_entry;
    item
}

/// Consume the library only. The last slash, band, member path, aliases and
/// version are all owned by the ordinary use-path and qualifier parsers.
pub(super) fn prefix(source: &str) -> Option<&str> {
    let (_, _, mut rest) = authority(source)?;
    let mut has_name = false;
    while let Some(part) = rest.strip_prefix('/') {
        let (name, tail) = component(part);
        if !tail.starts_with('/') {
            let (band, _) = source_identifier(part)?;
            return (has_name && use_identifier_spelling(band))
                .then(|| &source[..source.len() - rest.len()]);
        }
        if matches!(name, "" | "." | "..") {
            return None;
        }
        has_name = true;
        rest = tail;
    }
    None
}

fn authority(source: &str) -> Option<(&str, u16, &str)> {
    let (host, rest) = take(source, |c| {
        c.is_ascii_alphanumeric() || matches!(c, b'.' | b'-')
    });
    if !host.contains('.') || host.len() > 253 || !host.split('.').all(label) {
        return None;
    }
    if let Some(after) = rest.strip_prefix(':') {
        let (port, tail) = take(after, |c| c.is_ascii_digit());
        let port = port.parse::<u16>().ok()?;
        (port != 0).then_some((host, port, tail))
    } else {
        Some((host, 443, rest))
    }
}

fn component(name: &str) -> (&str, &str) {
    take(name, |c| {
        c.is_ascii_alphanumeric() || matches!(c, b'-' | b'.' | b'_')
    })
}

/// Validate the library part of a saved route with the same grammar as a
/// source import. The host is case-insensitive. Keep the path verbatim.
pub fn remote_library(library: &str) -> Option<String> {
    let (host, port, suffix) = authority(library)?;
    let path = suffix.strip_prefix('/')?;
    if path
        .split('/')
        .any(|part| matches!(part, "" | "." | "..") || !component(part).1.is_empty())
    {
        return None;
    }
    let mut result = host.to_ascii_lowercase();
    if port != 443 {
        result.push(':');
        result.push_str(&port.to_string());
    }
    result.push('/');
    result.push_str(path);
    Some(result)
}

fn label(text: &str) -> bool {
    (1..=63).contains(&text.len()) && !text.starts_with('-') && !text.ends_with('-')
}

fn take(source: &str, valid: impl Fn(u8) -> bool) -> (&str, &str) {
    let end = source
        .bytes()
        .position(|c| !valid(c))
        .unwrap_or(source.len());
    source.split_at(end)
}

pub(super) fn emit(projection: &mut Projection, i: SyntaxIn, library: &str) {
    for (index, segment) in library.split('/').enumerate() {
        if index != 0 {
            projection.separator(Separator::Slash);
            i.state.token(SyntaxKind::Slash.into(), "/");
        }
        projection.segment(segment);
        i.state.token(SyntaxKind::Identifier.into(), segment);
    }
}
