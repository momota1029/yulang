//! Negative spelling tests for lexical queries. Each bit covers all
//! spellings mapped to it. Collisions always take the full lookup path.
use std::{
    collections::{HashMap, hash_map::Entry},
    hash::BuildHasher,
};

#[derive(Clone, Debug, Default)]
pub(in super::super) struct NameFilter([u64; 8]);

impl NameFilter {
    #[inline]
    fn bit(name: &str) -> (usize, u64) {
        let hash = rustc_hash::FxBuildHasher.hash_one(name) as usize;
        ((hash >> 6) & 7, 1 << (hash & 63))
    }

    pub(in super::super) fn include(&mut self, name: &str) {
        let (word, bit) = Self::bit(name);
        self.0[word] |= bit;
    }

    #[inline]
    pub(in super::super) fn may_contain(&self, name: &str) -> bool {
        let (word, bit) = Self::bit(name);
        self.0[word] & bit != 0
    }
}

// Most probes of these declaration tables miss. Keep the ordinary
// randomized table authoritative and record spellings at insertion.
#[derive(Clone, Debug)]
pub(in super::super) struct NameMap<V> {
    names: NameFilter,
    values: HashMap<String, V>,
}

impl<V> Default for NameMap<V> {
    fn default() -> Self {
        Self {
            names: NameFilter::default(),
            values: HashMap::new(),
        }
    }
}

impl<V> NameMap<V> {
    pub(in super::super) fn entry(&mut self, name: String) -> Entry<'_, String, V> {
        self.names.include(&name);
        self.values.entry(name)
    }

    pub(in super::super) fn insert(&mut self, name: String, value: V) -> Option<V> {
        self.names.include(&name);
        self.values.insert(name, value)
    }

    #[inline]
    pub(super) fn may_contain(&self, name: &str) -> bool {
        !self.values.is_empty() && self.names.may_contain(name)
    }

    #[inline]
    pub(in super::super) fn get(&self, name: &str) -> Option<&V> {
        if !self.may_contain(name) {
            return None;
        }
        self.values.get(name)
    }

    pub(in super::super) fn contains_key(&self, name: &str) -> bool {
        self.get(name).is_some()
    }

    pub(in super::super) fn is_empty(&self) -> bool {
        self.values.is_empty()
    }

    pub(in super::super) fn keys(&self) -> impl Iterator<Item = &String> {
        self.values.keys()
    }

    pub(in super::super) fn iter(&self) -> impl Iterator<Item = (&String, &V)> {
        self.values.iter()
    }

    pub(in super::super) fn iter_mut(&mut self) -> impl Iterator<Item = (&String, &mut V)> {
        self.values.iter_mut()
    }
}

impl<V> std::ops::Index<&str> for NameMap<V> {
    type Output = V;

    fn index(&self, name: &str) -> &V {
        &self.values[name]
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn colliding_spellings_retain_distinct_entries() {
        let mut seen = HashMap::new();
        let mut table = NameMap::default();
        for i in 0..=512 {
            let name = format!("名前{i}");
            if let Some(first) = seen.insert(NameFilter::bit(&name), name.clone()) {
                // A set bit cannot stand in for an exact hit. The value
                // None, on the other hand, is a present ambiguous name.
                table.insert(first.clone(), None);
                assert!(table.names.may_contain(&name));
                assert!(!table.contains_key(&name));
                table.entry(name.clone()).or_insert(Some(i));
                assert_eq!(table.get(&first), Some(&None));
                assert_eq!(table.get(&name), Some(&Some(i)));
                return;
            }
        }
        unreachable!("513 spellings for 512 bits");
    }
}
