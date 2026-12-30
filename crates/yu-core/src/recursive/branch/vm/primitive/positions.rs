//! Byte offsets into one immutable string, scoped to this execution.
//! Single reads need only a prefix. Repeated random accesses can share
//! a bounded table of the same extended grapheme boundaries.
use super::slice;
use std::sync::Arc;
use unicode_segmentation::UnicodeSegmentation;

#[derive(Default)]
pub(crate) struct Positions(Option<Box<Entry>>);

struct Entry {
    text: Arc<str>,
    map: Map,
}

enum Map {
    First,
    Bytes,
    Edges(Vec<u32>),
}

impl Positions {
    pub(crate) fn slice(&mut self, s: &Arc<str>, lo: usize, hi: usize) -> Option<(usize, usize)> {
        if lo > hi || hi > s.len() {
            return None;
        }
        // Keep at most 1 MiB of source and 4 MiB of offsets. No table
        // for short prefixes, independent of the size of the suffix.
        if hi < 32 || s.len() > 1 << 20 {
            return slice(s, lo, hi);
        }
        let Some(entry) = self.0.as_mut().filter(|entry| Arc::ptr_eq(&entry.text, s)) else {
            self.0 = Some(Box::new(Entry {
                text: s.clone(),
                map: Map::First,
            }));
            return slice(s, lo, hi);
        };
        if let Map::First = entry.map {
            entry.map = if s.is_ascii() && !s.as_bytes().contains(&b'\r') {
                Map::Bytes
            } else {
                let mut edges = Vec::new();
                if edges.try_reserve_exact(s.len() + 1).is_err() {
                    return slice(s, lo, hi);
                }
                edges.extend(s.grapheme_indices(true).map(|(i, _)| i as u32));
                edges.push(s.len() as u32);
                Map::Edges(edges)
            };
        }
        match &entry.map {
            Map::First => unreachable!(),
            Map::Bytes => Some((lo, hi)),
            Map::Edges(v) => Some((*v.get(lo)? as usize, *v.get(hi)? as usize)),
        }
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
}
