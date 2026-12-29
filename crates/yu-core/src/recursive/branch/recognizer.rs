//! §9. A rule tries alternatives at the original input cursor. Once
//! one succeeds, a full match never retries a different alternative.
//! Captures are borrowed until the full match commits. See Fresh.Rule.
use super::primitive::plain_edge;
use smallvec::{SmallVec, smallvec};
use std::sync::Arc;

use unicode_segmentation::{GraphemeIndices, UnicodeSegmentation};

#[derive(PartialEq, Eq)]
#[cfg_attr(
    all(feature = "syntax", feature = "pdf", not(target_family = "wasm")),
    derive(serde::Serialize, serde::Deserialize)
)]
pub(crate) struct Rule {
    pub names: Vec<String>,
    pub positional: usize,
    pub alternatives: Vec<Vec<Item>>,
}

#[derive(PartialEq, Eq)]
#[cfg_attr(
    all(feature = "syntax", feature = "pdf", not(target_family = "wasm")),
    derive(serde::Serialize, serde::Deserialize)
)]
pub(crate) struct Item {
    pub atom: Atom,
    pub save: Option<usize>,
    pub repeat: Repeat,
}

#[derive(PartialEq, Eq)]
#[cfg_attr(
    all(feature = "syntax", feature = "pdf", not(target_family = "wasm")),
    derive(serde::Serialize, serde::Deserialize)
)]
pub(crate) enum Atom {
    Token(Arc<str>),
    Word,
    Rest,
    Rule(Arc<Rule>),
}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
#[cfg_attr(
    all(feature = "syntax", feature = "pdf", not(target_family = "wasm")),
    derive(serde::Serialize, serde::Deserialize)
)]
pub(crate) enum Repeat {
    #[default]
    One,
    Many,
    Some,
    Optional,
    LazyMany,
    LazySome,
    /// Interior `..` advances by one grapheme and captures one string.
    Span,
}

#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(
    all(feature = "syntax", feature = "pdf", not(target_family = "wasm")),
    derive(serde::Serialize, serde::Deserialize)
)]
pub(crate) enum Mode {
    Whole,
    Prefix,
}

pub(crate) type Captures<'s> = SmallVec<[&'s str; 4]>;

pub(crate) struct Recognition<'s> {
    pub fields: Option<Captures<'s>>,
    // Only the parse effect needs a position and an expected label.
    pub advance: usize,
    pub expected: Option<Arc<str>>,
}

impl Rule {
    pub(crate) fn width(&self, mode: Mode) -> usize {
        self.names.len()
            + if mode == Mode::Prefix {
                self.positional
            } else {
                0
            }
    }

    pub(crate) fn whole<'s>(&self, text: &'s str) -> Option<Captures<'s>> {
        self.run(text, Mode::Whole).fields
    }

    pub(crate) fn run<'s>(&self, text: &'s str, mode: Mode) -> Recognition<'s> {
        let mut input = Input::new(text, mode);
        let mut values = smallvec![""; self.width(mode)];
        let end = self.prefix(&mut input, 0, Some(&mut values), mode);
        let mut result = Recognition {
            fields: end
                .filter(|&i| mode == Mode::Prefix || i == text.len())
                .map(|_| values),
            advance: 0,
            expected: None,
        };
        if mode == Mode::Prefix {
            let offset = match (end, input.failure) {
                (Some(i), _) => i,
                (_, Some((i, label))) => {
                    result.expected = Some(label);
                    i
                }
                _ => 0,
            };
            result.advance = text[..offset].graphemes(true).count();
        }
        result
    }

    // A pure rule can only depend on the input and its current cut.
    // Each alternative writes exactly the same slots before committing.
    fn prefix<'s>(
        &self,
        input: &mut Input<'s>,
        start: usize,
        mut output: Option<&mut [&'s str]>,
        mode: Mode,
    ) -> Option<usize> {
        for sequence in &self.alternatives {
            let mut cursor = start;
            let mut index = 0;
            // An earlier prefix commits this alternative even when
            // retrying its lazy repetitions cannot reach the end.
            let mut partial = None;
            let mut retries = Retries::default();
            loop {
                while let Some(op) = sequence.get(index) {
                    let Some(next) = op.consume(input, cursor) else {
                        input.reject(&op.atom, cursor);
                        break;
                    };
                    if op.repeat.lazy() && !retries.start(input, op, index, cursor, next) {
                        break;
                    }
                    if let Some(i) = op.save
                        && let Some(value) = output.as_deref_mut().and_then(|xs| xs.get_mut(i))
                    {
                        *value = &input.text[cursor..next];
                    }
                    cursor = next;
                    index += 1;
                }
                if index == sequence.len() {
                    if mode == Mode::Prefix || cursor == input.text.len() {
                        return Some(cursor);
                    }
                    partial = Some(cursor);
                }
                let Some(retry) = retries.advance(input, sequence) else {
                    break;
                };
                if let Some(slot) = sequence[retry.index].save
                    && let Some(value) = output.as_deref_mut().and_then(|xs| xs.get_mut(slot))
                {
                    *value = &input.text[retry.begin..retry.at];
                }
                cursor = retry.at;
                index = retry.index + 1;
            }
            if partial.is_some() {
                return partial;
            }
        }
        None
    }
}

// Each pending item retains its own capture start. A pure suffix can be
// revisited from several earlier splits, but it depends only on the cut.
#[derive(Default)]
struct Retries {
    pending: SmallVec<[Retry; 4]>,
    visited: rustc_hash::FxHashSet<(usize, usize)>,
    floors: SmallVec<[usize; 4]>,
}

struct Retry {
    index: usize,
    begin: usize,
    at: usize,
    stop: usize,
}

impl Retries {
    fn start(
        &mut self,
        input: &Input<'_>,
        op: &Item,
        index: usize,
        begin: usize,
        at: usize,
    ) -> bool {
        let mut stop = input.text.len() + 1;
        if !self.pending.is_empty() {
            if op.contiguous(input) {
                // Backtracking to an earlier split means that every cut
                // from the previous start onward has failed. This includes
                // cuts skipped in one step by a literal search.
                if self.floors.len() <= index {
                    self.floors.resize(index + 1, stop);
                }
                stop = self.floors[index];
                if at >= stop {
                    return false;
                }
                self.floors[index] = at;
            } else if !self.visited.insert((index, at)) {
                return false;
            }
        }
        if op.repeat != Repeat::LazySome || begin < at {
            self.pending.push(Retry {
                index,
                begin,
                at,
                stop,
            });
        }
        true
    }

    fn advance(&mut self, input: &mut Input<'_>, sequence: &[Item]) -> Option<&Retry> {
        while let Some(mut retry) = self.pending.pop() {
            let i = retry.index;
            let op = &sequence[i];
            let Some(next) = op.extend(input, retry.at, retry.stop, sequence.get(i + 1)) else {
                continue;
            };
            if next == retry.at || next >= retry.stop {
                continue;
            }
            if !self.pending.is_empty() && !op.contiguous(input) && !self.visited.insert((i, next))
            {
                continue;
            }
            retry.at = next;
            self.pending.push(retry);
            return self.pending.last();
        }
        None
    }
}

impl Repeat {
    pub(crate) fn lazy(self) -> bool {
        matches!(self, Self::LazyMany | Self::LazySome | Self::Span)
    }
}

struct Input<'s> {
    text: &'s str,
    graphemes: Option<GraphemeIndices<'s>>,
    boundaries: Vec<usize>,
    failure: Option<(usize, Arc<str>)>,
    report: bool,
    #[cfg(test)]
    searched: usize,
}

impl<'s> Input<'s> {
    fn new(text: &'s str, mode: Mode) -> Self {
        Self {
            text,
            graphemes: None,
            boundaries: Vec::new(),
            failure: None,
            report: mode == Mode::Prefix,
            #[cfg(test)]
            searched: 0,
        }
    }

    fn reject(&mut self, atom: &Atom, at: usize) {
        if !self.report || self.failure.as_ref().is_some_and(|(i, _)| *i > at) {
            return;
        }
        let label = match atom {
            Atom::Token(s) => s.clone(),
            Atom::Word => "word".into(),
            Atom::Rule(_) | Atom::Rest => return,
        };
        self.failure = Some((at, label));
    }

    fn boundary(&mut self, offset: usize) -> bool {
        // The two adjacent bytes can certify this cut even when the
        // unexamined payload contains Unicode. CR LF still goes to the index.
        if plain_edge(self.text, offset) {
            return true;
        }
        self.indexed_boundary(offset)
    }

    fn indexed_boundary(&mut self, offset: usize) -> bool {
        // Rules can backtrack or nest. Extend the boundary index from the
        // original text once, never by resegmenting a suffix at a new cursor.
        let mut last = self.boundaries.last().copied().unwrap_or(0);
        let iter = self
            .graphemes
            .get_or_insert_with(|| self.text.grapheme_indices(true));
        while last < offset {
            let Some((start, grapheme)) = iter.next() else {
                return false;
            };
            last = start + grapheme.len();
            self.boundaries.push(last);
        }
        last == offset || self.boundaries.binary_search(&offset).is_ok()
    }

    // Advance just one scalar before searching again, so overlapping
    // occurrences are kept. A byte match can start inside a grapheme.
    fn next_token(&mut self, mut at: usize, stop: usize, token: &str) -> Option<usize> {
        // A candidate may begin before the limit and end on its far side.
        let end = self.text.floor_char_boundary(stop - 1 + token.len());
        loop {
            at += self.text[at..].chars().next()?.len_utf8();
            if at >= stop {
                return None;
            }
            let tail = &self.text[at..end];
            let found = tail.find(token);
            #[cfg(test)]
            {
                self.searched += found.map_or(tail.len(), |i| i + token.len());
            }
            at += found?;
            if self.boundary(at) {
                return Some(at);
            }
        }
    }
}

impl Item {
    // An interior span can stop at every subsequent grapheme boundary.
    // Other repetitions may miss cuts. Keep exact visits for diagnostics.
    fn contiguous(&self, input: &Input<'_>) -> bool {
        self.repeat == Repeat::Span && !input.report
    }

    fn extend(
        &self,
        input: &mut Input<'_>,
        at: usize,
        stop: usize,
        suffix: Option<&Item>,
    ) -> Option<usize> {
        if self.repeat != Repeat::Span {
            return self.atom.consume(input, at);
        }
        if at == input.text.len() {
            return None;
        }
        // A required nonempty literal cannot match at any skipped cut.
        // Keep individual failures when reporting how far parsing got.
        if !input.report
            && let Some(Item {
                atom: Atom::Token(s),
                repeat: Repeat::One,
                ..
            }) = suffix
            && !s.is_empty()
        {
            return input.next_token(at, stop, s);
        }
        if plain_edge(input.text, at + 1) {
            return Some(at + 1);
        }
        Some(at + input.text[at..].graphemes(true).next()?.len())
    }

    fn consume(&self, input: &mut Input<'_>, mut cursor: usize) -> Option<usize> {
        match self.repeat {
            Repeat::LazyMany => return Some(cursor),
            Repeat::Span => return input.boundary(cursor).then_some(cursor),
            Repeat::LazySome => return self.atom.consume(input, cursor),
            _ => {}
        }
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
    // On the first non-ASCII byte the preceding bytes were all complete
    // word characters. Resume the Unicode predicate at that exact cut.
    for (at, byte) in s.bytes().enumerate() {
        if byte.is_ascii_alphanumeric() || byte == b'_' {
            continue;
        }
        if byte.is_ascii() {
            return &s[..at];
        }
        let rest = s[at..].trim_start_matches(|c: char| c.is_alphanumeric() || c == '_');
        return &s[..s.len() - rest.len()];
    }
    s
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
            Self::Rule(rule) => rule.prefix(input, cursor, None, Mode::Prefix),
        }
    }
}

#[cfg(test)]
mod tests;
