//! BiocFiles.encodeNames and level_codes. Assign codes on insertion so
//! the order of the dictionary's buckets never affects the result.
use super::{List, Value};
use rustc_hash::FxBuildHasher;
use std::{
    collections::{HashMap, hash_map::Entry},
    hash::BuildHasher,
};

mod direct;
pub(super) use direct::encode as delimited;

pub(super) fn levels(items: &[Value]) -> Option<(List, List)> {
    let (names, codes) = encode(items.iter(), |v| match v {
        Value::Text(s) => Some(s.as_ref()),
        _ => None,
    })?;
    Some((List::leaf(names), List::ints(codes)))
}

// Both machines can borrow keys from their own list representation.
// Only the codes need space for every row. Clone a name on its first
// occurrence and let str equality resolve collisions without normalization.
pub(crate) fn encode<'a, T: Clone + 'a>(
    items: impl ExactSizeIterator<Item = &'a T>,
    key: impl Fn(&'a T) -> Option<&'a str>,
) -> Option<(Vec<T>, Vec<i64>)> {
    encode_items(items, key, T::clone)
}

pub(super) fn from_fields<'a>(
    items: impl ExactSizeIterator<Item = &'a str>,
) -> Option<(List, List)> {
    let (names, codes) = encode_items(items, Some, |s| Value::Text(s.into()))?;
    Some((List::leaf(names), List::ints(codes)))
}

const SLOTS: usize = 4096;

fn encode_items<'a, T: Copy, U>(
    items: impl ExactSizeIterator<Item = T>,
    key: impl Fn(T) -> Option<&'a str>,
    keep: impl Fn(T) -> U,
) -> Option<(Vec<U>, Vec<i64>)> {
    // Bound the short-name table by the size of the code array.
    let mut slots = if items.len() >= 3 * SLOTS {
        vec![None; SLOTS]
    } else {
        Vec::new()
    };
    let mut index = HashMap::new();
    let mut names = Vec::new();
    let mut codes = Vec::with_capacity(items.len());
    for item in items {
        let name = key(item)?;
        let mut insert = || {
            let code = i64::try_from(names.len()).ok()?;
            names.push(keep(item));
            Some(code)
        };
        if !slots.is_empty()
            && name.len() <= 16
            && let Some(i) = probe(&slots, FxBuildHasher.hash_one(name) as usize % SLOTS, name)
        {
            codes.push(match slots[i] {
                Some((_, code)) => code,
                None => {
                    let code = insert()?;
                    slots[i] = Some((name, code));
                    code
                }
            });
            continue;
        }
        codes.push(match index.entry(name) {
            Entry::Occupied(entry) => *entry.get(),
            Entry::Vacant(entry) => *entry.insert(insert()?),
        });
    }
    Some((names, codes))
}

// Stop at the first empty or matching slot. Slots never change owners,
// so a key that misses all four probes will always miss them and stay
// in the randomized dictionary.
#[inline]
fn probe(slots: &[Option<(&str, i64)>], start: usize, name: &str) -> Option<usize> {
    (start..start + 4)
        .map(|i| i % SLOTS)
        .find(|&i| slots[i].is_none_or(|(stored, _)| short_eq(stored.as_bytes(), name.as_bytes())))
}

// For 8..=16 bytes the two ends cover every byte, even when they
// overlap. Fixed-size comparisons can reuse the loads for the hash.
#[inline]
fn short_eq(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    if (8..=16).contains(&a.len()) {
        return a.first_chunk::<8>() == b.first_chunk::<8>()
            && a.last_chunk::<8>() == b.last_chunk::<8>();
    }
    a == b
}

#[cfg(test)]
mod tests {
    use super::*;

    fn text(s: &str) -> Value {
        Value::Text(s.into())
    }

    #[test]
    fn short_name_comparisons_cover_each_byte() {
        for n in 0..=17 {
            let bytes = vec![0; n];
            assert!(short_eq(&bytes, &bytes));
            assert!(!short_eq(&bytes, &vec![0; n + 1]));
            for i in 0..n {
                let mut changed = bytes.clone();
                changed[i] = 1;
                assert!(!short_eq(&bytes, &changed));
            }
        }
    }

    #[test]
    fn colliding_short_names_reuse_their_slots_across_wraparound() {
        let mut slots = vec![None; SLOTS];
        let start = SLOTS - 1;
        let keys = ["", "a", "a\0", "猫"];
        for (code, key) in keys.into_iter().enumerate() {
            let i = probe(&slots, start, key).unwrap();
            assert!(slots[i].is_none());
            slots[i] = Some((key, code as i64));
        }
        assert!(probe(&slots, start, "a\0\0").is_none());
        for (code, key) in keys.into_iter().enumerate().rev() {
            let i = probe(&slots, start, key).unwrap();
            assert_eq!(slots[i], Some((key, code as i64)));
        }
    }

    #[test]
    fn empty_and_non_text_columns() {
        let (names, codes) = levels(&[]).unwrap();
        assert_eq!((names.len(), codes.len()), (0, 0));
        assert!(levels(&[text("first"), Value::Bit(false)]).is_none());
    }

    #[test]
    fn equal_text_from_separate_allocations_reuses_the_first_code() {
        let items = ["", "猫", "é", "e\u{301}", "猫", "", "é", "猫\0"].map(text);
        let (names, codes) = levels(&items).unwrap();
        assert_eq!(names.slice(), ["", "猫", "é", "e\u{301}", "猫\0"].map(text));
        assert_eq!(
            codes.slice(),
            [0, 1, 2, 3, 1, 0, 2, 4].map(|n| Value::Num(n.into()))
        );
    }

    #[test]
    fn collisions_and_long_names_keep_their_first_codes() {
        // More distinct short names than slots forces collisions.
        let mut keys: Vec<_> = (0..5000).map(|i| format!("x{i}")).collect();
        keys.extend(["", "長い名前の列の値", "猫", "a\0"].map(String::from));
        let rows = keys.iter().chain(keys.iter().rev()).chain(keys.iter());
        let data: Vec<_> = rows.map(|s| s.as_str()).collect();
        let (names, codes) = encode_items(data.into_iter(), Some, |s| s).unwrap();
        assert_eq!(names, keys);
        let ids = 0..keys.len() as i64;
        assert!(
            codes
                .into_iter()
                .eq(ids.clone().chain(ids.clone().rev()).chain(ids))
        );
    }

    #[test]
    fn codes_match_linear_first_occurrence_across_dictionary_growth() {
        let keys: Vec<_> = (0..257).map(|i| format!("key-{i}")).collect();
        let rows: Vec<_> = keys.iter().chain(keys.iter().rev()).collect();
        let (names, codes) = encode(rows.iter(), |s| Some(s.as_str())).unwrap();
        assert!(names.into_iter().eq(keys.iter()));
        assert_eq!(codes.len(), rows.len());
        for (key, code) in rows.into_iter().zip(codes) {
            assert_eq!(keys.iter().position(|k| k == key), Some(code as usize));
        }
    }
}
