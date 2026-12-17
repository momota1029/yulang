//! Comments in executable document text. The source map uses the same
//! boundaries as the lossless parser, including an otherwise empty line.
use super::*;

fn one(source: &str, at: usize) -> Option<(SyntaxKind, usize)> {
    let rest = &source[at..];
    if rest.starts_with("//")
        && source[..at]
            .chars()
            .next_back()
            .is_none_or(char::is_whitespace)
    {
        let end = rest.find(['\r', '\n']).unwrap_or(rest.len());
        return Some((SyntaxKind::LineComment, at + end));
    }
    if !rest.starts_with("/*") {
        return None;
    }
    let mut depth = 1;
    let mut pos = at + 2;
    let bytes = source.as_bytes();
    while pos + 1 < bytes.len() {
        match (bytes[pos], bytes[pos + 1]) {
            (b'/', b'*') => {
                depth += 1;
                pos += 2;
            }
            (b'*', b'/') => {
                pos += 2;
                depth -= 1;
                if depth == 0 {
                    return Some((SyntaxKind::BlockComment, pos));
                }
            }
            _ => pos += 1,
        }
    }
    Some((SyntaxKind::Error, source.len()))
}

/// If a comment begins here, return its kind and exclusive byte end.
/// In text, a comment-only line also owns its indentation and terminator.
/// Call only in ordinary executable text, outside math and Yulang holes.
pub fn yumark_comment(source: &str, at: usize) -> Option<(SyntaxKind, usize)> {
    let before = source.get(..at)?;
    if !before.is_empty() && !before.ends_with(['\r', '\n']) {
        return one(source, at);
    }
    let skip = |i| source.len() - source[i..].trim_start_matches([' ', '\t']).len();
    let start = skip(at);
    let (kind, end) = one(source, start)?;
    let mut tail = skip(end);
    while let Some((more, next)) = one(source, tail) {
        if more == SyntaxKind::Error {
            break;
        }
        tail = skip(next);
    }
    let suffix = &source[tail..];
    if suffix.is_empty() || suffix.starts_with(['\r', '\n']) {
        let len = if suffix.starts_with("\r\n") {
            2
        } else {
            usize::from(!suffix.is_empty())
        };
        return Some((kind, tail + len));
    }
    (start == at).then_some((kind, end))
}

impl<S: Sink> Parser<'_, '_, '_, S>
where
    S::Checkpoint: 'static,
{
    pub(super) fn comment(&mut self, end: usize, math: bool) -> bool {
        let start = self.position;
        let input = &self.source[..end];
        let found = if math {
            one(input, start)
        } else {
            yumark_comment(input, start)
        };
        let Some((kind, stop)) = found else {
            return false;
        };
        if kind == SyntaxKind::Error {
            self.sink.enter(kind);
            self.emit_token(SyntaxKind::BlockComment, start..stop);
            self.sink.exit();
        } else {
            self.emit_token(kind, start..stop);
        }
        true
    }
}
