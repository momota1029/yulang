//! WP-18 source matching, independent of grammar admission and recovery.
use super::opaque_region::skip_source_opaque;
use crate::{
    cursor::{LexIn, LexRecover},
    operator_table::OperatorTable,
};
use chasa_recover::In;

pub(crate) struct UnmatchedOpeners {
    unmatched: Positions,
    paired_closers: Positions,
    lines: Vec<(usize, usize)>,
}

/// A prefix ending outside any open delimiter, opaque token or indentation.
/// Later input cannot change an answer in that prefix. In particular, an
/// article's executable header need not scan the subsequent manuscript.
pub(crate) struct Matching<'a> {
    source: &'a str,
    operators: &'a OperatorTable,
    next: usize,
    stack: Vec<(usize, usize, Option<usize>)>,
    settled: UnmatchedOpeners,
}

impl<'a> Matching<'a> {
    pub(crate) fn new(source: &'a str, operators: &'a OperatorTable) -> Self {
        Self {
            source,
            operators,
            next: 0,
            stack: Vec::new(),
            settled: UnmatchedOpeners {
                unmatched: Positions::default(),
                paired_closers: Positions::default(),
                lines: vec![(0, 0)],
            },
        }
    }

    pub(crate) fn line_indentation(&mut self, position: usize) -> usize {
        self.through(position).line_indentation(position)
    }

    pub(crate) fn contains(&mut self, position: usize) -> bool {
        self.through(position).contains(position)
    }

    pub(crate) fn closer_is_paired(&mut self, position: usize) -> bool {
        self.through(position).closer_is_paired(position)
    }

    fn through(&mut self, position: usize) -> &UnmatchedOpeners {
        if self.next <= position && self.next < self.source.len() {
            self.advance(position);
        }
        &self.settled
    }

    fn advance(&mut self, position: usize) {
        let source = self.source;
        let UnmatchedOpeners {
            unmatched,
            paired_closers,
            lines,
        } = &mut self.settled;
        // Each frame also links to the previous opener of its own kind. A
        // foreign closer with no opener is O(1), even on `((((...]]]]...`.
        let stack = &mut self.stack;
        debug_assert!(stack.is_empty());
        let mut last = [None; 3];
        let mut remaining = &source[self.next..];
        let mut recover = LexRecover::new(self.operators);
        let mut first_on_line = self.next == 0;
        let mut indentation = 0;
        while !remaining.is_empty() {
            let origin = source.len() - remaining.len();
            if origin > position && stack.is_empty() && !first_on_line {
                self.next = origin;
                return;
            }
            let before = remaining;
            let skipped = {
                let i: LexIn = In::new(&mut remaining, &mut recover, ());
                skip_source_opaque(i, origin, first_on_line.then_some(indentation), unmatched)
            };
            if !skipped {
                let ch = remaining.chars().next().unwrap();
                remaining = if ch == '-' {
                    &remaining[remaining.bytes().take_while(|byte| *byte == b'-').count()..]
                } else {
                    super::lexer::source_identifier(remaining)
                        .map_or(&remaining[ch.len_utf8()..], |(_, suffix)| suffix)
                };
                let kind = match ch {
                    '(' | ')' => Some(0),
                    '[' | ']' => Some(1),
                    '{' | '}' => Some(2),
                    _ => None,
                };
                if let Some(kind) = kind {
                    if matches!(ch, '(' | '[' | '{') {
                        let previous = last[kind];
                        last[kind] = Some(stack.len());
                        stack.push((origin, kind, previous));
                    } else if let Some(index) = last[kind] {
                        paired_closers.insert(origin);
                        while stack.len() > index {
                            let (at, popped_kind, previous) = stack.pop().unwrap();
                            last[popped_kind] = previous;
                            if stack.len() != index {
                                unmatched.insert(at);
                            }
                        }
                    }
                }
            }
            // Each settled byte is charged once here, including opaque bodies;
            // never search backward for the start of a physical line.
            for (offset, ch) in before[..before.len() - remaining.len()].char_indices() {
                match ch {
                    '\r' | '\n' => {
                        first_on_line = true;
                        indentation = 0;
                        lines.push((origin + offset + 1, 0));
                    }
                    ' ' | '\t' if first_on_line => {
                        indentation += 1;
                        lines.last_mut().unwrap().1 = indentation;
                    }
                    _ => first_on_line = false,
                }
            }
        }
        for (at, _, _) in stack.drain(..) {
            unmatched.insert(at);
        }
        self.next = source.len();
    }
}

impl UnmatchedOpeners {
    #[cfg(test)]
    pub(crate) fn scan(source: &str, operators: &OperatorTable) -> Self {
        let mut scan = Matching::new(source, operators);
        scan.through(source.len());
        scan.settled
    }

    pub(crate) fn line_indentation(&self, position: usize) -> usize {
        let line = self.lines.partition_point(|(start, _)| *start <= position);
        self.lines[line - 1].1
    }

    pub(crate) fn contains(&self, position: usize) -> bool {
        self.unmatched.contains(position)
    }

    pub(crate) fn closer_is_paired(&self, position: usize) -> bool {
        self.paired_closers.contains(position)
    }
}

// The unvisited suffix has no entries. A balanced file needs no storage
// for unmatched openers, even if it is a large manuscript.
#[derive(Default)]
pub(super) struct Positions(Vec<u64>);

impl Positions {
    pub(super) fn insert(&mut self, position: usize) {
        let index = position / 64;
        if index >= self.0.len() {
            self.0.resize(index + 1, 0);
        }
        self.0[index] |= 1 << (position % 64);
    }

    fn contains(&self, position: usize) -> bool {
        self.0
            .get(position / 64)
            .is_some_and(|word| word & (1 << (position % 64)) != 0)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_closed_header_does_not_scan_the_manuscript() {
        let head = "write_article manuscript::get()";
        let source = format!("{head}\n\n...\n{}", "本文に ( と ] がある。\n".repeat(4096));
        let operators = OperatorTable::empty();
        let mut matching = Matching::new(&source, &operators);
        assert_eq!(matching.line_indentation(0), 0);
        assert!(!matching.contains(head.len() - 2));
        assert_eq!(matching.next, head.len());
        assert!(matching.settled.unmatched.0.is_empty());
        assert_eq!(matching.settled.paired_closers.0.len(), 1);
    }

    #[test]
    fn every_resume_matches_an_uninterrupted_scan() {
        let operators = OperatorTable::empty();
        for source in [
            "  \tmy α = ([x)\r\n   -- ( 文書\n\tmy b = {[x]}\n",
            "my x = \"(s)\"  /* ) /* ( */ */ \r\n  my c = rule { (x) }",
            "x  '[a (b) ]\n  a(\n\tb)\n  c\n { ( [ } \n   ",
            "([a\nmy x = \" ) \"\nmy y = 2]",
            "a // foo (\n\t\t\n\t\t  ",
        ] {
            let all = UnmatchedOpeners::scan(source, &operators);
            let mut part = Matching::new(source, &operators);
            for pos in (0..=source.len()).chain((0..source.len()).rev()) {
                assert_eq!(part.line_indentation(pos), all.line_indentation(pos));
                assert_eq!(part.contains(pos), all.contains(pos));
                assert_eq!(part.closer_is_paired(pos), all.closer_is_paired(pos));
            }
        }
    }
}
