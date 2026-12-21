//! §9. A rule tries alternatives at the original input cursor. Once
//! one succeeds, a full match never retries a different alternative.
//! Captures are borrowed until the full match commits. See Fresh.Rule.
use std::sync::Arc;

use unicode_segmentation::{GraphemeIndices, UnicodeSegmentation};

#[derive(PartialEq, Eq)]
pub(crate) struct Rule {
    pub names: Vec<String>,
    pub alternatives: Vec<Vec<Item>>,
}

#[derive(PartialEq, Eq)]
pub(crate) struct Item {
    pub atom: Atom,
    pub save: Option<usize>,
    pub repeat: Repeat,
}

#[derive(PartialEq, Eq)]
pub(crate) enum Atom {
    Token(Arc<str>),
    Word,
    Rest,
    Rule(Arc<Rule>),
}

#[derive(Default, PartialEq, Eq)]
pub(crate) enum Repeat {
    #[default]
    One,
    Many,
    Some,
    Optional,
}

impl Rule {
    pub(crate) fn whole<'s>(&self, text: &'s str) -> Option<Vec<&'s str>> {
        let mut input = Input {
            text,
            graphemes: text.grapheme_indices(true),
            boundaries: Vec::new(),
        };
        let (end, values) = self.prefix(&mut input, 0)?;
        (end == text.len()).then_some(values)
    }

    fn prefix<'s>(&self, input: &mut Input<'s>, start: usize) -> Option<(usize, Vec<&'s str>)> {
        let mut values = vec![""; self.names.len()];
        // Each successful alternative writes all the same capture keys.
        'choice: for sequence in &self.alternatives {
            let mut cursor = start;
            for op in sequence {
                let Some(next) = op.consume(input, cursor) else {
                    continue 'choice;
                };
                if let Some(i) = op.save {
                    values[i] = &input.text[cursor..next];
                }
                cursor = next;
            }
            return Some((cursor, values));
        }
        None
    }
}

struct Input<'s> {
    text: &'s str,
    graphemes: GraphemeIndices<'s>,
    boundaries: Vec<usize>,
}

impl Input<'_> {
    fn boundary(&mut self, offset: usize) -> bool {
        if offset == 0 || offset == self.text.len() {
            return true;
        }
        // Rules can backtrack or nest. Extend the boundary index from the
        // original text once, never by resegmenting a suffix at a new cursor.
        let mut last = self.boundaries.last().copied().unwrap_or(0);
        while last < offset {
            let Some((start, grapheme)) = self.graphemes.next() else {
                return false;
            };
            last = start + grapheme.len();
            self.boundaries.push(last);
        }
        last == offset || self.boundaries.binary_search(&offset).is_ok()
    }
}

impl Item {
    fn consume(&self, input: &mut Input<'_>, mut cursor: usize) -> Option<usize> {
        let mut any = false;
        loop {
            let Some(next) = self.atom.consume(input, cursor) else {
                return (any || matches!(self.repeat, Repeat::Many | Repeat::Optional))
                    .then_some(cursor);
            };
            if matches!(self.repeat, Repeat::One | Repeat::Optional) || next == cursor {
                return Some(next);
            }
            any = true;
            cursor = next;
        }
    }
}

pub(crate) fn word_prefix(s: &str) -> &str {
    let rest = s.trim_start_matches(|c: char| c.is_alphanumeric() || c == '_');
    &s[..s.len() - rest.len()]
}

impl Atom {
    fn consume(&self, input: &mut Input<'_>, cursor: usize) -> Option<usize> {
        match self {
            Self::Token(prefix) => {
                let rest = &input.text[cursor..];
                if !rest.starts_with(prefix.as_ref()) {
                    return None;
                }
                let end = cursor + prefix.len();
                (input.boundary(cursor) && input.boundary(end)).then_some(end)
            }
            Self::Rest => Some(input.text.len()),
            Self::Word => {
                let word = word_prefix(&input.text[cursor..]);
                (!word.is_empty()).then_some(cursor + word.len())
            }
            Self::Rule(rule) => rule.prefix(input, cursor).map(|x| x.0),
        }
    }
}
