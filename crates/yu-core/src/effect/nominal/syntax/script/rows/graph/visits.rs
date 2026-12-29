//! A traversal carries a single field or operation through the graph.
//! Look up its bit once per seed. Keep the mapping until the whole
//! pass ends, so repeated seeds and conversion cycles share visits.
use super::Id;
use std::collections::{HashMap, HashSet};
use std::hash::Hash;

pub(super) struct Visits<K> {
    masks: HashMap<K, u32>,
    rows: Vec<u32>,
    extra: HashSet<(Id, K)>,
}

impl<K: Copy + Eq + Hash> Visits<K> {
    pub(super) fn new(rows: usize) -> Self {
        Self {
            masks: HashMap::default(),
            rows: vec![0; rows],
            extra: HashSet::default(),
        }
    }

    pub(super) fn for_key(&mut self, key: K) -> impl FnMut(Id) -> bool + '_ {
        let n = self.masks.len();
        let bit = if n < u32::BITS as usize {
            *self.masks.entry(key).or_insert(1 << n)
        } else {
            // Keep existing stamps and store only overflow pairs.
            self.masks.get(&key).copied().unwrap_or(0)
        };
        move |row| {
            if bit == 0 {
                return self.extra.insert((row, key));
            }
            let old = self.rows[row];
            self.rows[row] = old | bit;
            old & bit == 0
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn equal_field_names_from_different_layouts_share_a_bit() {
        let names = [String::from("width"), String::from("width")];
        let mut seen = Visits::new(2);
        assert!(seen.for_key(&names[0])(1));
        assert!(!seen.for_key(&names[1])(1));
        assert!(seen.for_key(&names[1])(0));
    }

    #[test]
    fn repeated_and_converted_keys_keep_their_rows_across_overflow() {
        let mut expected = HashSet::new();
        let mut visits = Visits::new(13);
        for i in (0..80).chain((0..80).rev()).chain(0..80) {
            let key = (i / 5, i % 5);
            let mut first = visits.for_key(key);
            for row in [0, i as usize % 13, 0, 3, 12] {
                assert_eq!(first(row), expected.insert((row, key)));
            }
        }
    }
}
