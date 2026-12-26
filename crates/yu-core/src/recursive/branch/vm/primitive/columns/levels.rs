//! BiocFiles.encodeNames and level_codes. Assign codes on insertion so
//! the order of the dictionary's buckets never affects the result.
use super::{List, Value};
use std::collections::{HashMap, hash_map::Entry};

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

fn encode_items<'a, T: Copy, U>(
    items: impl ExactSizeIterator<Item = T>,
    key: impl Fn(T) -> Option<&'a str>,
    keep: impl Fn(T) -> U,
) -> Option<(Vec<U>, Vec<i64>)> {
    let mut index = HashMap::new();
    let mut names = Vec::new();
    let mut codes = Vec::with_capacity(items.len());
    for item in items {
        let code = match index.entry(key(item)?) {
            Entry::Occupied(entry) => *entry.get(),
            Entry::Vacant(entry) => {
                let code = i64::try_from(names.len()).ok()?;
                names.push(keep(item));
                entry.insert(code);
                code
            }
        };
        codes.push(code);
    }
    Some((names, codes))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn text(s: &str) -> Value {
        Value::Text(s.into())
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
