//! NestedColumns.sizes. On success the flat sequence consists of
//! complete rows of exactly the same positive width, including the header.
use super::super::super::lists::FieldRanges;
use super::super::fields::each_cell;

mod ascii;
mod plain;

pub(crate) struct Rectangle {
    pub(crate) width: usize,
    pub(crate) cells: FieldRanges,
}

pub(crate) fn rectangle(text: &str, sep: &str) -> Option<Rectangle> {
    // Reject quoted input before allocating any speculative offsets,
    // even if the first quote follows a large unquoted prefix.
    if sep.is_empty() || text.contains('"') {
        return None;
    }
    if let [byte] = sep.as_bytes()
        && let Some(grid) = plain::unquoted(text, *byte)
    {
        return Some(grid);
    }
    if let [byte] = sep.as_bytes()
        && !matches!(byte, b'\r' | b'\n')
        && text.len() <= u32::MAX as usize
        && text.is_ascii()
    {
        return ascii::read(text, *byte);
    }
    general(text, sep)
}

// Retain native offsets for large files and general grapheme splitting.
fn general(text: &str, sep: &str) -> Option<Rectangle> {
    let mut cells = Vec::new();
    let mut width = 0;
    // Keep the newline until trimming, as in str_lines. The extra
    // empty line after a final LF would emit no fields.
    for line in text.split_inclusive('\n') {
        let first = cells.len();
        each_cell(line, sep, |s| {
            // Empty results need not point into the original text.
            let start = if s.is_empty() {
                0
            } else {
                s.as_ptr().addr() - text.as_ptr().addr()
            };
            cells.push(start..start + s.len());
        });
        let count = cells.len() - first;
        if count == 0 {
            continue;
        }
        if width == 0 {
            width = count;
        } else if width != count {
            return None;
        }
    }
    (width > 0).then_some(Rectangle {
        width,
        cells: FieldRanges::Wide(cells),
    })
}

#[cfg(test)]
mod tests {
    use super::super::super::{Value, cells};
    use super::*;

    #[test]
    fn positions_match_trimmed_rows_and_reject_irregular_input() {
        for (text, sep) in [
            (" \n x , y \r\n a , b\n,\n", ","),
            ("k\tv\n\t\n\n \t ", "\t"),
            ("名・量\n 人 ・ 0.1 \n", "・"),
            ("one\rfield\n two\n", ";"),
            ("a,\u{301},b\nx,y\n", ","),
            ("a::b::c\r\n:: :: ", "::"),
            ("a\n\n\u{3000}\n-0", ","),
        ] {
            let data = rectangle(text, sep).unwrap();
            let expected: Vec<_> = text
                .split_inclusive('\n')
                .map(|line| cells(line, sep))
                .filter(|row| !row.is_empty())
                .collect();
            assert_eq!(data.width, expected[0].len());
            let actual: Vec<_> = (0..data.cells.len())
                .map(|i| Value::Text(text[data.cells.get(i).unwrap()].into()))
                .collect();
            assert!(actual.iter().eq(expected.iter().flatten()));
        }
        for text in ["", " \n", "x,y\n1\n", "a\na,b", "a,b\n\"x,y\",2"] {
            assert!(rectangle(text, ",").is_none());
        }
    }
}
