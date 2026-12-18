//! Bidirectional UTF-16 locations. Keep CRLF out of the addressable line
//! and reject partial surrogate edits before mutating the current buffer.
use lsp_types::{Position, Range, TextDocumentContentChangeEvent};
use std::{collections::BTreeMap, ops::Range as Bytes};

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
        self.advance(offset, &mut (0, Position::default()))
    }

    fn advance(&self, offset: usize, cursor: &mut (usize, Position)) -> Position {
        let offset = self.text.floor_char_boundary(offset.min(self.text.len()));
        let line = self.starts.partition_point(|&n| n <= offset) - 1;
        let r = self.line(line);
        let end = offset.min(r.end);
        let (start, col) = if cursor.1.line as usize == line {
            (cursor.0, cursor.1.character)
        } else {
            (r.start, 0)
        };
        let pos = Position::new(
            line as u32,
            col + self.text[start..end].encode_utf16().count() as u32,
        );
        *cursor = (end, pos);
        pos
    }

    pub fn range(&self, r: &Bytes<usize>) -> Range {
        Range::new(self.position(r.start), self.position(r.end))
    }
}

/// Diagnostics may be nested or share the very same insertion point.
/// Convert the distinct endpoints in byte order without repeatedly
/// decoding the start of a long line, then preserve diagnostic order.
pub fn ranges<'r>(
    text: &str,
    spans: impl ExactSizeIterator<Item = &'r Bytes<usize>> + Clone,
) -> Vec<Range> {
    if spans.len() == 0 {
        return Vec::new();
    }
    let lines = Lines::new(text);
    if spans.len() == 1 {
        return spans.map(|r| lines.range(r)).collect();
    }
    let mut points = BTreeMap::new();
    for r in spans.clone() {
        points.insert(r.start, Position::default());
        points.insert(r.end, Position::default());
    }
    let mut cursor = (0, Position::default());
    for (&offset, pos) in &mut points {
        *pos = lines.advance(offset, &mut cursor);
    }
    spans
        .map(|r| Range::new(points[&r.start], points[&r.end]))
        .collect()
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

#[test]
fn overlapping_diagnostics_follow_the_single_position_mapping() {
    let input = "漢🦋文\r\na\rxyz\n";
    let spans = [
        0..input.len(),
        3..10,
        7..10,
        10..10,
        10..10,
        12..13,
        0..7,
        11..12,
    ];
    let lines = Lines::new(input);
    let expected: Vec<_> = spans.iter().map(|r| lines.range(r)).collect();
    assert_eq!(ranges(input, spans.iter()), expected);
    assert_eq!(ranges(input, spans[..1].iter()), &expected[..1]);
    assert!(ranges(input, spans[..0].iter()).is_empty());
}
