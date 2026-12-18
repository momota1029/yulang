//! Bidirectional UTF-16 locations. Keep CRLF out of the addressable line
//! and reject partial surrogate edits before mutating the current buffer.
use lsp_types::{Position, Range, TextDocumentContentChangeEvent};
use std::ops::Range as Bytes;

pub struct Lines<'a> {
    text: &'a str,
    starts: Vec<usize>,
}

impl<'a> Lines<'a> {
    pub fn new(text: &'a str) -> Self {
        let mut starts = vec![0];
        let mut it = text.as_bytes().iter().enumerate().peekable();
        while let Some((i, &b)) = it.next() {
            if b == b'\r' && it.peek().is_some_and(|(_, next)| **next == b'\n') {
                it.next();
                starts.push(i + 2);
            } else if matches!(b, b'\n' | b'\r') {
                starts.push(i + 1);
            }
        }
        Self { text, starts }
    }

    pub fn line(&self, line: usize) -> Bytes<usize> {
        let start = self.starts[line];
        let end = self
            .starts
            .get(line + 1)
            .copied()
            .unwrap_or(self.text.len());
        start..start + self.text[start..end].trim_end_matches(['\r', '\n']).len()
    }

    pub fn byte(&self, pos: Position) -> Option<usize> {
        let line = pos.line as usize;
        self.starts.get(line)?;
        let r = self.line(line);
        let mut units = pos.character as usize;
        for (i, c) in self.text[r.clone()].char_indices() {
            if units == 0 {
                return Some(r.start + i);
            }
            units = units.checked_sub(c.len_utf16())?;
        }
        Some(r.end)
    }

    pub fn position(&self, offset: usize) -> Position {
        let offset = self.text.floor_char_boundary(offset.min(self.text.len()));
        let line = self.starts.partition_point(|&n| n <= offset) - 1;
        let r = self.line(line);
        Position::new(
            line as u32,
            self.text[r.start..offset.min(r.end)].encode_utf16().count() as u32,
        )
    }

    pub fn range(&self, r: &Bytes<usize>) -> Range {
        Range::new(self.position(r.start), self.position(r.end))
    }
}

pub fn edit(text: &str, changes: Vec<TextDocumentContentChangeEvent>) -> Option<String> {
    let mut next = text.to_owned();
    for change in changes {
        if let Some(range) = change.range {
            let lines = Lines::new(&next);
            let start = lines.byte(range.start)?;
            let end = lines.byte(range.end)?;
            if start > end {
                return None;
            }
            next.replace_range(start..end, &change.text);
        } else {
            next = change.text;
        }
    }
    Some(next)
}

#[test]
fn surrogate_and_line_endings() {
    let input = "漢🦋文\r\na\rxyz\n";
    let lines = Lines::new(input);
    assert_eq!(lines.byte(Position::new(0, 2)), None);
    assert_eq!(lines.byte(Position::new(0, 10)), Some(10));
    for i in [0, 3, 7, 10, 12, 13, 14, 17, 18] {
        assert_eq!(lines.byte(lines.position(i)), Some(i));
    }
}
