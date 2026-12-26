//! A direct dictionary for columns where few bits vary. The sample
//! chooses a fixed partition, never which spelling or code to return.
use super::{List, Value};
use std::{collections::HashMap, ops::Range};

const SLOTS: usize = 1 << 12;
const SAMPLE: usize = 64;

pub(in super::super) fn encode(list: &List) -> Option<(List, List)> {
    let (text, spans) = list.delimited_spans()?;
    if spans.len() < 3 * SLOTS {
        return None;
    }
    // Sample both consecutive and scattered rows. A fixed stride
    // alone can repeatedly select the same element of a periodic key.
    let half = SAMPLE / 2;
    let step = spans.len() / half;
    let bytes = text.as_bytes();
    let sample = spans
        .clone()
        .take(half)
        .chain(spans.clone().skip(half).step_by(step).take(half))
        .map(|r| &bytes[r]);
    let pattern = Pattern::learn(sample)?;
    let (names, codes) = assign(text, spans, pattern);
    Some((List::leaf(names), List::ints(codes)))
}

// Every spelling belongs to exactly one dictionary throughout the
// column, including outliers unseen in the sample. Number insertions
// across both dictionaries in source order (BiocFiles.encodeNames).
fn assign(
    text: &str,
    spans: impl ExactSizeIterator<Item = Range<usize>>,
    pattern: Pattern,
) -> (Vec<Value>, Vec<i64>) {
    let mut direct = vec![-1i64; SLOTS];
    let mut other = HashMap::new();
    let mut names = Vec::new();
    let mut codes = Vec::with_capacity(spans.len());
    for r in spans {
        let code = if let Some(i) = pattern.slot(&text.as_bytes()[r.clone()]) {
            &mut direct[i]
        } else {
            other.entry(&text[r.clone()]).or_insert(-1)
        };
        if *code < 0 {
            // Delimited offsets and thus the number of cells fit in u32.
            *code = names.len() as i64;
            names.push(Value::Text(text[r].into()));
        }
        codes.push(*code);
    }
    (names, codes)
}

struct Pattern {
    width: usize,
    prefix: u64,
    prefix_mask: u64,
    base: u64,
    varying: u64,
}

impl Pattern {
    fn learn<'a>(mut sample: impl Iterator<Item = &'a [u8]>) -> Option<Self> {
        let first = sample.next()?;
        let width = first.len();
        if !(1..=16).contains(&width) {
            return None;
        }
        // The last word carries all variable bits. For 9..=16 bytes
        // compare only the part of the first word preceding the last.
        let mut pattern = Self {
            width,
            prefix: u64::from_le_bytes(first.first_chunk().copied().unwrap_or_default()),
            prefix_mask: u64::MAX.checked_shr(((16 - width) * 8) as u32).unwrap_or(0),
            base: 0,
            varying: 0,
        };
        pattern.base = pattern.word(first)?;
        for s in sample {
            pattern.varying |= pattern.word(s)? ^ pattern.base;
        }
        // Each bit maps to its position modulo 12. The population
        // count is preserved exactly when no two variable bits share
        // a destination. Then folding is injective on every subset.
        let mask = pattern.varying;
        (mask.count_ones() == fold(mask).count_ones()).then_some(pattern)
    }

    #[inline]
    fn word(&self, s: &[u8]) -> Option<u64> {
        if s.len() != self.width {
            return None;
        }
        if let Some(last) = s.last_chunk() {
            let head = u64::from_le_bytes(*s.first_chunk()?);
            if (head ^ self.prefix) & self.prefix_mask != 0 {
                return None;
            }
            Some(u64::from_le_bytes(*last))
        } else {
            let mut padded = [0; 8];
            padded[..s.len()].copy_from_slice(s);
            Some(u64::from_le_bytes(padded))
        }
    }

    #[inline]
    fn slot(&self, s: &[u8]) -> Option<usize> {
        let delta = self.word(s)? ^ self.base;
        (delta & !self.varying == 0).then(|| fold(delta))
    }
}

#[inline]
fn fold(x: u64) -> usize {
    let x = x | (x >> 48);
    let x = x | (x >> 24);
    let x = x | (x >> 12);
    x as usize & (SLOTS - 1)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn folding_preserves_every_source_bit_and_rejects_collisions() {
        let base = [0u8; 8];
        for i in 0..64 {
            assert_eq!(fold(1u64 << i), 1 << (i % 12));
            for j in 0..i {
                let other = ((1u64 << i) | (1u64 << j)).to_le_bytes();
                let pattern = Pattern::learn([base.as_slice(), &other].into_iter());
                assert_eq!(pattern.is_some(), i % 12 != j % 12);
            }
        }
        let mask = 0x0f0f0f00_00000000u64;
        let varying = mask.to_le_bytes();
        let p = Pattern::learn([base.as_slice(), &varying].into_iter()).unwrap();
        let mut used = [false; SLOTS];
        let mut x = mask;
        loop {
            let i = p.slot(&x.to_le_bytes()).unwrap();
            assert!(!used[i]);
            used[i] = true;
            if x == 0 {
                break;
            }
            x = (x - 1) & mask;
        }
        assert!(used.into_iter().all(|hit| hit));
    }

    #[test]
    fn the_fixed_part_covers_every_byte_and_the_length() {
        for n in 1..=16 {
            let base = vec![0; n];
            let mut variant = base.clone();
            variant[n - 1] = 3;
            let plan = Pattern::learn([base.as_slice(), &variant].into_iter()).unwrap();
            assert_ne!(plan.slot(&base), plan.slot(&variant));
            assert_eq!(plan.slot(&vec![0; n + 1]), None);
            assert_eq!(plan.slot(&base[..n - 1]), None);
            for i in 0..n {
                let mut changed = variant.clone();
                changed[i] ^= 0x80;
                assert_eq!(plan.slot(&changed), None);
            }
        }
        for bad in [b"".as_slice(), b"0123456789abcdefg"] {
            assert!(Pattern::learn([bad].into_iter()).is_none());
        }
        assert!(Pattern::learn([b"ab".as_slice(), b"a"].into_iter()).is_none());
        assert!(Pattern::learn([b"abcdefgh0".as_slice(), b"Abcdefgh0"].into_iter()).is_none());
    }

    #[test]
    fn sampled_and_unsampled_names_share_one_first_seen_order() {
        // Only source-01 and source-02 occur at sampled positions.
        // Other names differ in prefix, fixed bit or width.
        let keys = [
            "source-01",
            "Source-01",
            "source-21",
            "source-02",
            "",
            "source-00",
            "source-01-extra",
        ];
        let mut text = String::from("a,k,b\n");
        let mut input = Vec::new();
        for i in 0..3 * SLOTS {
            let key = if i <= SAMPLE / 2 || (i - SAMPLE / 2) % (3 * SLOTS / (SAMPLE / 2)) == 0 {
                ["source-01", "source-02"][i % 2]
            } else {
                keys[i % keys.len()]
            };
            input.push(key);
            text.push_str(&format!("7,{key},1\n"));
        }
        let (sizes, cells) = List::table(&text.into(), ",").unwrap();
        let col = cells.project(&sizes, 1).unwrap();
        let (names, codes) = encode(&col).unwrap();
        let (expected, ids) =
            super::super::encode_items(input.into_iter(), Some, |s| Value::Text(s.into())).unwrap();
        assert_eq!(names.slice(), expected.as_slice());
        assert_eq!(codes.slice(), List::ints(ids).slice());
    }
}
