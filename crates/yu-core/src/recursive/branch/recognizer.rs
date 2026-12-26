//! §9. A rule tries alternatives at the original input cursor. Once
//! one succeeds, a full match never retries a different alternative.
//! Captures are borrowed until the full match commits. See Fresh.Rule.
use super::primitive::plain_edge;
use smallvec::{SmallVec, smallvec};
use std::sync::Arc;

use unicode_segmentation::{GraphemeIndices, UnicodeSegmentation};

#[derive(PartialEq, Eq)]
pub(crate) struct Rule {
    pub names: Vec<String>,
    pub positional: usize,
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

#[derive(Clone, Copy, Default, PartialEq, Eq)]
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
        let mut input = Input {
            text,
            graphemes: text.grapheme_indices(true),
            boundaries: Vec::new(),
            failure: None,
            report: mode == Mode::Prefix,
        };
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
            let mut retries = SmallVec::<[(usize, usize, usize); 4]>::new();
            let mut visited = rustc_hash::FxHashSet::default();
            'attempt: loop {
                while let Some(op) = sequence.get(index) {
                    let Some(next) = op.consume(input, cursor) else {
                        input.reject(&op.atom, cursor);
                        break;
                    };
                    if op.repeat.lazy() {
                        // A second lazy item can revisit the same pure
                        // suffix from several different earlier splits.
                        if !retries.is_empty() && !visited.insert((index, next)) {
                            break;
                        }
                        if op.repeat != Repeat::LazySome || cursor < next {
                            retries.push((index, cursor, next));
                        }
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
                while let Some((i, begin, at)) = retries.pop() {
                    let op = &sequence[i];
                    let Some(next) = op.extend(input, at) else {
                        continue;
                    };
                    if next == at || !retries.is_empty() && !visited.insert((i, next)) {
                        continue;
                    }
                    retries.push((i, begin, next));
                    if let Some(slot) = op.save
                        && let Some(value) = output.as_deref_mut().and_then(|xs| xs.get_mut(slot))
                    {
                        *value = &input.text[begin..next];
                    }
                    cursor = next;
                    index = i + 1;
                    continue 'attempt;
                }
                break;
            }
            if partial.is_some() {
                return partial;
            }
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
    graphemes: GraphemeIndices<'s>,
    boundaries: Vec<usize>,
    failure: Option<(usize, Arc<str>)>,
    report: bool,
}

impl Input<'_> {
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
    fn extend(&self, input: &mut Input<'_>, at: usize) -> Option<usize> {
        if self.repeat != Repeat::Span {
            return self.atom.consume(input, at);
        }
        if at == input.text.len() {
            return None;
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
            Self::Rule(rule) => rule.prefix(input, cursor, None, Mode::Prefix),
        }
    }
}
