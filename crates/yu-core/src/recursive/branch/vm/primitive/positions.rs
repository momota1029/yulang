//! Byte offsets and line endings for immutable strings in this execution.
//! The first access of either kind only scans the requested prefix.
use super::{line_bounds, slice};
use std::sync::Arc;
use unicode_segmentation::UnicodeSegmentation;

const DOCUMENTS: usize = 4;
const LIMIT: usize = 1 << 20;

#[derive(Default)]
pub(crate) struct Positions(Vec<Entry>);

struct Entry {
    text: Arc<str>,
    map: Map,
    lines: Lines,
}

enum Map {
    Cold,
    Seen,
    Bytes,
    Edges(Vec<u32>),
}

enum Lines {
    Cold,
    Seen,
    Ends(Vec<u32>),
    Uncached,
}

impl Entry {
    fn charge(&self) -> usize {
        self.text.len()
            + match &self.lines {
                Lines::Ends(v) => v.len() - 1,
                _ => 0,
            }
    }

    fn prepare(&mut self) -> Option<()> {
        if matches!(self.map, Map::Cold | Map::Seen) {
            let s = &self.text;
            self.map = if s.is_ascii() && !s.as_bytes().contains(&b'\r') {
                Map::Bytes
            } else {
                let mut edges = Vec::new();
                edges.try_reserve_exact(s.len() + 1).ok()?;
                edges.extend(s.grapheme_indices(true).map(|(i, _)| i as u32));
                edges.push(s.len() as u32);
                Map::Edges(edges)
            };
        }
        Some(())
    }

    fn prepare_lines(&mut self) -> Option<()> {
        // Only LF and CRLF end a line in str_line_bounds. In both cases
        // the last byte of that extended grapheme is LF.
        let n = self.text.as_bytes().iter().filter(|&&b| b == b'\n').count();
        if self.text.len() + n > LIMIT {
            self.lines = Lines::Uncached;
            return None;
        }
        self.prepare()?;
        let bytes = self.text.as_bytes();
        let mut ends = Vec::new();
        ends.try_reserve_exact(n + 1).ok()?;
        let last = match &self.map {
            Map::Bytes => {
                ends.extend(self.text.match_indices('\n').map(|(i, _)| (i + 1) as u32));
                bytes.len()
            }
            Map::Edges(edges) => {
                for (i, &end) in edges.iter().enumerate().skip(1) {
                    if bytes[end as usize - 1] == b'\n' {
                        ends.push(i as u32);
                    }
                }
                edges.len() - 1
            }
            _ => unreachable!(),
        };
        // Keep the final line even if the string ends with LF.
        ends.push(last as u32);
        self.lines = Lines::Ends(ends);
        Some(())
    }
}

impl Positions {
    // Charge one offset per source byte plus one per LF for a built
    // line index. Apart from at most two sentinels per document this
    // bounds retained text to 1 MiB and u32 offsets to 4 MiB in total.
    fn trim(&mut self) {
        let mut free = LIMIT;
        let mut keep = 0;
        for entry in &self.0 {
            let Some(left) = free.checked_sub(entry.charge()) else {
                break;
            };
            free = left;
            keep += 1;
        }
        self.0.truncate(keep);
    }

    fn visit(&mut self, s: &Arc<str>) -> &mut Entry {
        if let Some(i) = self.0.iter().position(|e| Arc::ptr_eq(&e.text, s)) {
            self.0[..=i].rotate_right(1);
        } else {
            self.0.truncate(DOCUMENTS - 1);
            self.0.insert(
                0,
                Entry {
                    text: s.clone(),
                    map: Map::Cold,
                    lines: Lines::Cold,
                },
            );
            self.trim();
        }
        &mut self.0[0]
    }

    pub(crate) fn slice(&mut self, s: &Arc<str>, lo: usize, hi: usize) -> Option<(usize, usize)> {
        if lo > hi || hi > s.len() {
            return None;
        }
        if hi < 32 || s.len() > LIMIT {
            return slice(s, lo, hi);
        }
        let entry = self.visit(s);
        if let Map::Cold = entry.map {
            entry.map = Map::Seen;
            return slice(s, lo, hi);
        }
        if entry.prepare().is_none() {
            return slice(s, lo, hi);
        }
        match &entry.map {
            Map::Cold | Map::Seen => unreachable!(),
            Map::Bytes => Some((lo, hi)),
            Map::Edges(v) => Some((*v.get(lo)? as usize, *v.get(hi)? as usize)),
        }
    }

    pub(super) fn line(&mut self, s: &Arc<str>, line: usize) -> Option<(usize, usize)> {
        if !(32..=LIMIT).contains(&s.len()) {
            return line_bounds(s, line);
        }
        let entry = self.visit(s);
        if let Lines::Cold = entry.lines {
            entry.lines = Lines::Seen;
        } else if matches!(entry.lines, Lines::Seen) && entry.prepare_lines().is_some() {
            self.trim();
        }
        let Lines::Ends(ends) = &self.0[0].lines else {
            return line_bounds(s, line);
        };
        let start = if line == 0 { 0 } else { *ends.get(line - 1)? };
        // The position just after the last line is a valid empty slice.
        Some((
            start as usize,
            ends.get(line).copied().unwrap_or(start) as usize,
        ))
    }
}
#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_slice_matches_a_fresh_extended_grapheme_iterator() {
        let mut index = Positions::default();
        let prefix = "a".repeat(32);
        for suffix in [
            "",
            "abcde",
            "\r\nz",
            "\rZ",
            "\u{301}よ",
            "👍🏼a",
            "🇦🇺🇳🇿🇨",
            "👨‍👧‍👧\r\n👩‍🔧",
            "क्षि",
            "\u{0600}ab",
            "e\u{301}\nあ",
        ] {
            let s: Arc<str> = format!("{prefix}{suffix}").into();
            let edges: Vec<_> = s
                .grapheme_indices(true)
                .map(|(n, _)| n)
                .chain([s.len()])
                .collect();
            for hi in (0..=s.len() + 1).rev() {
                for lo in 0..=s.len() + 1 {
                    let expected = edges
                        .get(lo)
                        .copied()
                        .zip(edges.get(hi).copied())
                        .filter(|(a, b)| a <= b);
                    assert_eq!(slice(&s, lo, hi), expected, "{suffix:?} {lo}..{hi}");
                    assert_eq!(index.slice(&s, lo, hi), expected, "{suffix:?} {lo}..{hi}");
                }
            }
            assert_eq!(index.slice(&s, usize::MAX, usize::MAX), None);
        }
    }

    #[test]
    fn cache_follows_the_allocation_and_leaves_oversized_text_unpinned() {
        let mut index = Positions::default();
        let a: Arc<str> = "xx".repeat(32).into();
        let b: Arc<str> = "\r\n".repeat(32).into();
        for s in [&a, &b, &a] {
            for _ in 0..3 {
                assert_eq!(index.slice(s, 31, 32), slice(s, 31, 32));
                assert_eq!(index.slice(s, 32, 33), slice(s, 32, 33));
            }
        }
        let large: Arc<str> = "a".repeat((1 << 20) + 1).into();
        for _ in 0..2 {
            assert_eq!(index.slice(&large, 31, 32), Some((31, 32)));
        }
        assert_eq!(Arc::strong_count(&large), 1);
    }

    #[test]
    fn lines_and_slices_share_positions_without_conflating_the_first_reads() {
        let mut index = Positions::default();
        for suffix in [
            "",
            "x\n",
            "\n\n",
            "x\ry\r\n",
            "e\u{301}よ",
            "👨‍👧‍👧\r\n👩‍🔧",
            "🇦🇺\n\nक्षि\n",
            "\u{2028}\rx\nb",
        ] {
            for prefix in ["a".repeat(32), "e\u{301}\r\n".repeat(12)] {
                let s: Arc<str> = format!("{prefix}{suffix}").into();
                let check = |index: &mut Positions, line| {
                    let range = index.line(&s, line);
                    assert_eq!(range, line_bounds(&s, line), "{s:?} {line}");
                    if let Some((start, stop)) = range {
                        assert_eq!(index.slice(&s, start, stop), slice(&s, start, stop));
                    }
                };
                check(&mut index, 0);
                assert!(matches!(index.0[0].map, Map::Cold | Map::Seen));
                assert!(matches!(index.0[0].lines, Lines::Seen));
                for i in (0..=s.len() + 2).rev().chain([usize::MAX]) {
                    check(&mut index, i);
                }
                assert!(matches!(index.0[0].lines, Lines::Ends(_)));
            }
        }
    }

    #[test]
    fn interleaved_reads_promote_entries_and_bound_combined_allocations() {
        let mut index = Positions::default();
        let docs: Vec<Arc<str>> = (0..=DOCUMENTS)
            .map(|_| "e\u{301}🍊\n".repeat(40).into())
            .collect();
        for _ in 0..4 {
            for s in &docs[..DOCUMENTS] {
                assert_eq!(index.slice(s, 34, 37), slice(s, 34, 37));
                assert_eq!(index.line(s, 38), line_bounds(s, 38));
            }
        }
        assert_eq!(index.0.len(), DOCUMENTS);
        assert!(
            index
                .0
                .iter()
                .all(|e| matches!(e.map, Map::Edges(_)) && matches!(e.lines, Lines::Ends(_)))
        );
        index.slice(&docs[0], 34, 37).unwrap();
        index.line(&docs[DOCUMENTS], 1).unwrap();
        assert_eq!(Arc::strong_count(&docs[0]), 2);
        assert_eq!(Arc::strong_count(&docs[1]), 1);

        let a: Arc<str> = "\r\n".repeat(LIMIT / 4).into();
        let b: Arc<str> = "z".repeat(LIMIT / 2).into();
        assert_eq!(index.line(&a, 6), Some((6, 7)));
        assert_eq!(index.slice(&b, 0, 120), Some((0, 120)));
        assert_eq!(index.0.len(), 2);
        assert_eq!(index.line(&a, 5), Some((5, 6)));
        assert_eq!(Arc::strong_count(&b), 1);
        assert!(index.0.iter().map(Entry::charge).sum::<usize>() <= LIMIT);
        let dense: Arc<str> = "\n".repeat(LIMIT).into();
        for _ in 0..3 {
            assert_eq!(index.line(&dense, 42), Some((42, 43)));
        }
        assert!(matches!(index.0[0].lines, Lines::Uncached));
        let large: Arc<str> = "\n".repeat(LIMIT + 1).into();
        assert_eq!(index.line(&large, 0), Some((0, 1)));
        assert_eq!(Arc::strong_count(&large), 1);
    }
}
