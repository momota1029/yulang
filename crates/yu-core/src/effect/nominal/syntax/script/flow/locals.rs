//! The first few lexical bindings fit in a short sequential scan. Large
//! scopes keep their randomized hash table even after individual removals.
//! The spelling stays inside the key when short, and longer names share
//! their bytes across cloned frames.
use super::{Data, Fields, HashMap};
use smol_str::SmolStr;

const LIMIT: usize = 7;

pub(in super::super) enum Locals {
    Few(Vec<(SmolStr, Data)>),
    Many(HashMap<SmolStr, Data>),
}

impl Clone for Locals {
    fn clone(&self) -> Self {
        match self {
            Self::Many(map) => Self::Many(map.clone()),
            Self::Few(xs) if xs.is_empty() => Self::default(),
            Self::Few(xs) => {
                // The block or pattern that forks a frame often adds
                // another local. Preserve room, but never spill early.
                let mut copy = Vec::with_capacity((xs.len() + 1).clamp(4, LIMIT));
                copy.extend_from_slice(xs);
                Self::Few(copy)
            }
        }
    }
}

impl Default for Locals {
    fn default() -> Self {
        Self::Few(Vec::new())
    }
}

impl Locals {
    pub(in super::super) fn len(&self) -> usize {
        match self {
            Self::Few(xs) => xs.len(),
            Self::Many(map) => map.len(),
        }
    }

    pub(in super::super) fn is_empty(&self) -> bool {
        self.len() == 0
    }

    #[inline]
    pub(in super::super) fn get(&self, name: &str) -> Option<&Data> {
        match self {
            Self::Few(xs) => xs
                .iter()
                .find_map(|(k, v)| (name == k.as_str()).then_some(v)),
            Self::Many(map) => map.get(name),
        }
    }

    pub(in super::super) fn get_mut(&mut self, name: &str) -> Option<&mut Data> {
        match self {
            Self::Few(xs) => xs
                .iter_mut()
                .find_map(|(k, v)| (name == k.as_str()).then_some(v)),
            Self::Many(map) => map.get_mut(name),
        }
    }

    pub(in super::super) fn to_fields(&self) -> Fields {
        self.iter()
            .map(|(k, v)| (k.to_owned(), v.clone()))
            .collect()
    }

    fn promote(xs: &mut Vec<(SmolStr, Data)>, extra: usize) -> HashMap<SmolStr, Data> {
        let capacity = xs.len().checked_add(extra).expect("capacity overflow");
        let mut map = HashMap::with_capacity(capacity);
        map.extend(std::mem::take(xs));
        map
    }

    pub(in super::super) fn reserve(&mut self, extra: usize) {
        match self {
            Self::Many(map) => map.reserve(extra),
            Self::Few(xs) if extra <= LIMIT - xs.len() => xs.reserve(extra),
            Self::Few(xs) => *self = Self::Many(Self::promote(xs, extra)),
        }
    }

    pub(in super::super) fn insert(&mut self, name: SmolStr, value: Data) -> Option<Data> {
        let xs = match self {
            Self::Many(map) => return map.insert(name, value),
            Self::Few(xs) => xs,
        };
        if let Some((_, old)) = xs.iter_mut().find(|(k, _)| *k == name) {
            return Some(std::mem::replace(old, value));
        }
        if xs.len() < LIMIT {
            xs.push((name, value));
        } else {
            let mut map = Self::promote(xs, 1);
            map.insert(name, value);
            *self = Self::Many(map);
        }
        None
    }

    pub(in super::super) fn remove(&mut self, name: &str) -> Option<Data> {
        match self {
            Self::Few(xs) => {
                let i = xs.iter().position(|(k, _)| k.as_str() == name)?;
                Some(xs.remove(i).1)
            }
            Self::Many(map) => map.remove(name),
        }
    }

    pub(in super::super) fn iter(&self) -> impl Iterator<Item = (&str, &Data)> {
        let (few, many) = match self {
            Self::Few(xs) => (xs.iter(), Default::default()),
            Self::Many(map) => (Default::default(), map.iter()),
        };
        few.map(|(k, v)| (k, v))
            .chain(many)
            .map(|(k, v)| (k.as_str(), v))
    }

    pub(in super::super) fn iter_mut(&mut self) -> impl Iterator<Item = (&str, &mut Data)> {
        let (few, many) = match self {
            Self::Few(xs) => (xs.iter_mut(), Default::default()),
            Self::Many(map) => (Default::default(), map.iter_mut()),
        };
        few.map(|(k, v)| (&*k, v))
            .chain(many)
            .map(|(k, v)| (k.as_str(), v))
    }

    pub(in super::super) fn keys(&self) -> impl Iterator<Item = &str> {
        self.iter().map(|(k, _)| k)
    }

    pub(in super::super) fn values(&self) -> impl Iterator<Item = &Data> {
        self.iter().map(|(_, v)| v)
    }

    pub(in super::super) fn values_mut(&mut self) -> impl Iterator<Item = &mut Data> {
        self.iter_mut().map(|(_, v)| v)
    }

    pub(in super::super) fn into_entries(self) -> impl Iterator<Item = (SmolStr, Data)> {
        let (few, many) = match self {
            Self::Few(xs) => (xs.into_iter(), Default::default()),
            Self::Many(map) => (Default::default(), map.into_iter()),
        };
        few.chain(many)
    }
}

impl<K: Into<SmolStr>> Extend<(K, Data)> for Locals {
    fn extend<I: IntoIterator<Item = (K, Data)>>(&mut self, entries: I) {
        for (name, value) in entries {
            self.insert(name.into(), value);
        }
    }
}

impl std::ops::Index<&str> for Locals {
    type Output = Data;
    fn index(&self, name: &str) -> &Data {
        self.get(name).unwrap()
    }
}

#[cfg(test)]
mod tests {
    use super::super::Env;
    use super::*;
    use std::rc::Rc;

    const KEYS: [&str; 9] = [
        "",
        "x",
        "é",
        "e\u{301}",
        "漢字",
        "x0",
        "x1",
        "12345678901234567890123456789012A",
        "12345678901234567890123456789012B",
    ];

    fn number(data: &Data) -> usize {
        let Data::Abstract(n) = data else {
            panic!("unexpected local")
        };
        *n
    }

    fn compare(names: &Locals, expected: &HashMap<&str, usize>) {
        assert_eq!(names.len(), expected.len());
        for key in KEYS {
            assert_eq!(names.get(key).map(number), expected.get(key).copied());
        }
        let entries: HashMap<_, _> = names
            .iter()
            .map(|(key, value)| (key, number(value)))
            .collect();
        assert_eq!(&entries, expected);
    }

    #[test]
    fn overwrite_remove_and_clone_match_a_map_across_promotion() {
        for mask in 0..(1usize << KEYS.len()) {
            let mut names = Locals::default();
            let mut expected = HashMap::new();
            for (i, key) in KEYS.iter().copied().enumerate() {
                if mask & (1 << i) == 0 {
                    continue;
                }
                assert!(names.insert(key.into(), Data::Abstract(i)).is_none());
                expected.insert(key, i);
            }
            let saved = names.clone();
            for (key, n) in &expected {
                let old = names.insert((*key).into(), Data::Abstract(n + 1)).unwrap();
                assert_eq!(number(&old), *n);
                *names.get_mut(key).unwrap() = Data::Abstract(*n);
            }
            compare(&names, &expected);
            assert_eq!(matches!(names, Locals::Few(_)), expected.len() <= LIMIT);
            let mut promoted = names.clone();
            promoted.reserve(KEYS.len() - expected.len());
            assert!(matches!(promoted, Locals::Many(_)));
            let mut remaining = expected.clone();
            for key in KEYS.into_iter().rev() {
                let removed = remaining.remove(key);
                assert_eq!(names.remove(key).as_ref().map(number), removed);
                assert_eq!(promoted.remove(key).as_ref().map(number), removed);
                compare(&names, &remaining);
                compare(&promoted, &remaining);
            }
            compare(&saved, &expected);
        }
    }

    #[test]
    fn publication_keeps_the_receivers_peers_and_replaces_only_local_names() {
        let mut scope = Env {
            peers: Some(Rc::new([("x".into(), Data::Abstract(13))].into())),
            ..Env::default()
        };
        let mut incoming = Env::default();
        for (i, key) in KEYS.iter().enumerate() {
            incoming.insert((*key).into(), Data::Abstract(i));
        }
        scope.publish(incoming.clone());
        assert_eq!(scope.get("x").map(number), Some(1));
        let mut next = Env::default();
        next.insert("x".into(), Data::Abstract(99));
        scope.publish(next);
        assert_eq!(scope.get("x").map(number), Some(99));
        scope.names.remove("x");
        assert_eq!(scope.get("x").map(number), Some(13));
        assert_eq!(scope.get("é").map(number), Some(2));
        assert_eq!(incoming.get("x").map(number), Some(1));
    }
}
