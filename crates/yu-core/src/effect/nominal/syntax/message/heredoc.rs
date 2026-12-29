//! §3.1. Measure only the literal's own physical lines. An escape or a
//! whole interpolation counts as content, even when it produces no text
//! or its expression spans several lines. No projected token moves.
use std::ops::Range;
use yu_syntax::{SyntaxKind as K, SyntaxNode};

pub(in super::super) struct Layout {
    body: Range<usize>,
    margin: usize,
}

// The first character of a least-indented line, its indent, and the
// closing delimiter's indent. Offsets are local to the original literal.
type Shallow = (Range<usize>, usize, usize);

// Like the lexer, count spaces and tabs, one column each. Keep the
// original separators of interior lines, including CRLF as a single break.
fn lines(mut text: &str) -> impl Iterator<Item = (&str, &str)> {
    std::iter::from_fn(move || {
        if text.is_empty() {
            return None;
        }
        let (line, tail) = text.split_at(text.find(['\r', '\n']).unwrap_or(text.len()));
        let (newline, rest) = tail.split_at(if tail.starts_with("\r\n") {
            2
        } else {
            usize::from(!tail.is_empty())
        });
        text = rest;
        Some((line, newline))
    })
}

impl Layout {
    pub(in super::super) fn measure(literal: &SyntaxNode) -> Result<Self, Shallow> {
        let mut offset = 0;
        let mut start = 0;
        let mut line_start = 0;
        let mut last_break: Option<usize> = None;
        let mut blank = true;
        let mut least = usize::MAX;
        let mut at = 0..0;
        for part in literal.green().children() {
            let end = offset + usize::from(part.text_len());
            let kind = part.kind();
            if kind == K::StringStart.into() {
                start = end;
                line_start = end;
            } else if kind == K::StringEnd.into() {
                if let Some(stop) = last_break.filter(|_| blank) {
                    let margin = offset - line_start;
                    if least < margin {
                        return Err((at, least, margin));
                    }
                    return Ok(Self {
                        body: start..stop.max(start),
                        margin,
                    });
                }
                return Ok(Self {
                    body: start..offset,
                    margin: if blank { 0 } else { least },
                });
            } else if kind == K::StringText.into() {
                let text = part.into_token().unwrap().text();
                for (line, newline) in lines(text) {
                    if blank {
                        let rest = line.trim_start_matches([' ', '\t']);
                        if let Some(ch) = rest.chars().next() {
                            let first = offset + line.len() - rest.len();
                            if first - line_start < least {
                                least = first - line_start;
                                at = first..first + ch.len_utf8();
                            }
                            blank = false;
                        }
                    }
                    offset += line.len();
                    if !newline.is_empty() {
                        if last_break.is_none() && offset == start {
                            start += newline.len();
                        }
                        last_break = Some(offset);
                        offset += newline.len();
                        line_start = offset;
                        blank = true;
                    }
                }
            } else if part.as_node().is_some() && blank {
                if offset - line_start < least {
                    least = offset - line_start;
                    at = offset..offset + 1; // \ or %
                }
                blank = false;
            }
            offset = end;
        }
        // An unfinished literal may still be visible in an editor. Its
        // missing terminator belongs to syntax recovery.
        Ok(Self {
            body: start..offset,
            margin: 0,
        })
    }

    pub(super) fn text(&self, offset: usize, text: &str) -> String {
        let start = self.body.start.max(offset);
        let end = self.body.end.min(offset + text.len());
        if end <= start {
            return String::new();
        }
        let mut result = String::with_capacity(end - start);
        // StringText is maximal. A second token in a line starts just
        // after a hole or an escape and its leading spaces belong to it.
        let mut leading = start == self.body.start;
        for (line, newline) in lines(&text[start - offset..end - offset]) {
            if !leading {
                result.push_str(line);
            } else if (newline.is_empty() && end < self.body.end)
                || !line.trim_start_matches([' ', '\t']).is_empty()
            {
                result.push_str(&line[self.margin..]);
            }
            result.push_str(newline);
            leading = true;
        }
        result
    }
}
