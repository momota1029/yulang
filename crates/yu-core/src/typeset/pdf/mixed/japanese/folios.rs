//! Keep physical page indices for links, binding and page parity. Only the
//! printed numbers and references restart when the book changes matter.
use super::super::ReservationKind;
use super::{BlockStyle, Book, Matter, Paragraph, Row};
use std::collections::BTreeMap;

// Page slots only grow during reflow. In front matter the first numeral
// is narrower than a digit. Pick the sample from the target paragraph,
// including forward references from the body or table of contents.
pub(super) fn prepare(blocks: &BTreeMap<usize, BlockStyle>, ps: &mut [Paragraph]) {
    let starts: BTreeMap<_, _> = blocks
        .iter()
        .filter_map(|(&i, b)| match b.matter {
            Some(Matter::Front) => Some((i, true)),
            Some(Matter::Main) => Some((i, false)),
            _ => None,
        })
        .collect();
    if !starts.values().any(|&v| v) {
        return;
    }
    for p in ps {
        for slot in &mut p.slots {
            if let ReservationKind::Page {
                target,
                automatic: true,
                ..
            } = slot.kind
                && slot.sample == "8"
                && starts.range(..=target).next_back().is_some_and(|(_, v)| *v)
            {
                slot.sample = "i".into();
            }
        }
    }
}

pub(in super::super) struct Folios<'a> {
    book: &'a Book,
    starts: Vec<(usize, Matter)>,
}

impl<'a> Folios<'a> {
    pub(in super::super) fn new(book: &'a Book) -> Self {
        Self {
            book,
            starts: Vec::new(),
        }
    }

    pub(in super::super) fn reset(&mut self) {
        self.starts.clear();
    }

    pub(in super::super) fn page(&mut self, index: usize, rows: &[Row], ps: &[Paragraph]) {
        if let Some(row) = rows.first()
            && row.glyphs.start == 0
            && let Some(kind @ (Matter::Front | Matter::Main)) =
                ps[row.paragraph].composition.matter
        {
            self.starts.push((index, kind));
        }
    }

    pub(in super::super) fn label(&self, index: usize) -> String {
        let end = self.starts.partition_point(|&(page, _)| page <= index);
        if let Some(&(first, kind)) = self.starts[..end].last() {
            let n = index - first + 1;
            if kind == Matter::Front {
                roman(n)
            } else {
                n.to_string()
            }
        } else {
            self.book.number(index).to_string()
        }
    }

    pub(super) fn folio(&self, index: usize) -> Option<(String, f32)> {
        let (text, align) = self.book.folio(index)?;
        if self.starts.is_empty() {
            return Some((text, align));
        }
        Some((
            format!(
                "{}{}{}",
                self.book.prefix,
                self.label(index),
                self.book.suffix
            ),
            align,
        ))
    }
}

pub(in super::super) fn roman(mut n: usize) -> String {
    let mut out = String::new();
    for (value, glyphs) in [
        (1000, "m"),
        (900, "cm"),
        (500, "d"),
        (400, "cd"),
        (100, "c"),
        (90, "xc"),
        (50, "l"),
        (40, "xl"),
        (10, "x"),
        (9, "ix"),
        (5, "v"),
        (4, "iv"),
        (1, "i"),
    ] {
        while n >= value {
            out.push_str(glyphs);
            n -= value;
        }
    }
    out
}

#[cfg(test)]
mod tests {
    #[test]
    fn roman_numerals_follow_latex() {
        for (n, label) in [
            (1, "i"),
            (4, "iv"),
            (8, "viii"),
            (19, "xix"),
            (49, "xlix"),
            (994, "cmxciv"),
            (2026, "mmxxvi"),
        ] {
            assert_eq!(super::roman(n), label);
        }
    }
}
