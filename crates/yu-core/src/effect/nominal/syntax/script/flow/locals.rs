//! ForkedNames.trace. A branch, suspension or closure holds a snapshot
//! of the current names. Copy bindings only for a shared write. A small
//! frame keeps its first entries in the same allocation as the counters.
use super::{Data, Fields, HashMap};
use smallvec::SmallVec;
use smol_str::SmolStr;
use std::rc::Rc;

const LIMIT: usize = 7;

type Short = SmallVec<[(SmolStr, Data); 4]>;
type Table = HashMap<SmolStr, Data>;

#[derive(Clone)]
pub(in super::super) enum Locals {
    Few(Option<Rc<Short>>),
    Many(Rc<Table>),
}

impl Default for Locals {
    fn default() -> Self {
        Self::Few(None)
    }
}

impl Locals {
    pub(in super::super) fn len(&self) -> usize {
        match self {
            Self::Few(xs) => xs.as_deref().map_or(0, Short::len),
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
                .as_ref()?
                .iter()
                .find_map(|(k, v)| (name == k.as_str()).then_some(v)),
            Self::Many(map) => map.get(name),
        }
    }

    pub(in super::super) fn get_mut(&mut self, name: &str) -> Option<&mut Data> {
        match self {
            Self::Few(xs) => {
                let xs = xs.as_mut()?;
                let i = xs.iter().position(|(k, _)| k.as_str() == name)?;
                Some(&mut Rc::make_mut(xs)[i].1)
            }
            Self::Many(map) => Rc::make_mut(map).get_mut(name),
        }
    }

    pub(in super::super) fn to_fields(&self) -> Fields {
        self.iter()
            .map(|(k, v)| (k.to_owned(), v.clone()))
            .collect()
    }

    // Keep the randomized hash table even after individual removals.
    fn promote(xs: &mut Option<Rc<Short>>, extra: usize) -> Table {
        let capacity = xs
            .as_deref()
            .map_or(0, Short::len)
            .checked_add(extra)
            .expect("capacity overflow");
        let mut map = Table::with_capacity(capacity);
        if let Some(xs) = xs.take() {
            map.extend(Rc::unwrap_or_clone(xs));
        }
        map
    }

    pub(in super::super) fn reserve(&mut self, extra: usize) {
        if extra == 0 {
            return;
        }
        match self {
            Self::Many(map) => Rc::make_mut(map).reserve(extra),
            Self::Few(xs) if extra <= LIMIT - xs.as_deref().map_or(0, Short::len) => {
                Rc::make_mut(xs.get_or_insert_with(Default::default)).reserve(extra);
            }
            Self::Few(xs) => *self = Self::Many(Rc::new(Self::promote(xs, extra))),
        }
    }

    pub(in super::super) fn insert(&mut self, name: SmolStr, value: Data) -> Option<Data> {
        let slots = match self {
            Self::Many(map) => return Rc::make_mut(map).insert(name, value),
            Self::Few(xs) => xs,
        };
        let xs = slots.get_or_insert_with(Default::default);
        if let Some(i) = xs.iter().position(|(k, _)| *k == name) {
            return Some(std::mem::replace(&mut Rc::make_mut(xs)[i].1, value));
        }
        if xs.len() < LIMIT {
            Rc::make_mut(xs).push((name, value));
        } else {
            let mut map = Self::promote(slots, 1);
            map.insert(name, value);
            *self = Self::Many(Rc::new(map));
        }
        None
    }

    pub(in super::super) fn remove(&mut self, name: &str) -> Option<Data> {
        match self {
            Self::Few(xs) => {
                let xs = xs.as_mut()?;
                let i = xs.iter().position(|(k, _)| k.as_str() == name)?;
                Some(Rc::make_mut(xs).remove(i).1)
            }
            Self::Many(map) => Rc::make_mut(map).remove(name),
        }
    }

    pub(in super::super) fn iter(&self) -> impl Iterator<Item = (&str, &Data)> {
        let (few, many) = match self {
            Self::Few(Some(xs)) => (xs.iter(), Default::default()),
            Self::Few(None) => Default::default(),
            Self::Many(map) => (Default::default(), map.iter()),
        };
        few.map(|(k, v)| (k, v))
            .chain(many)
            .map(|(k, v)| (k.as_str(), v))
    }

    pub(in super::super) fn iter_mut(&mut self) -> impl Iterator<Item = (&str, &mut Data)> {
        let (few, many) = match self {
            Self::Few(Some(xs)) => (Rc::make_mut(xs).iter_mut(), Default::default()),
            Self::Few(None) => Default::default(),
            Self::Many(map) => (Default::default(), Rc::make_mut(map).iter_mut()),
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
        // Keep the iterator small on the recursive compiler's stack.
        let (few, many) = match self {
            Self::Few(Some(xs)) => (
                Rc::unwrap_or_clone(xs).into_vec().into_iter(),
                Default::default(),
            ),
            Self::Few(None) => Default::default(),
            Self::Many(map) => (Default::default(), Rc::unwrap_or_clone(map).into_iter()),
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
    fn forks_share_storage_until_the_first_write_and_consume_independently() {
        fn shared(a: &Locals, b: &Locals) -> bool {
            match (a, b) {
                (Locals::Few(Some(a)), Locals::Few(Some(b))) => Rc::ptr_eq(a, b),
                (Locals::Many(a), Locals::Many(b)) => Rc::ptr_eq(a, b),
                _ => false,
            }
        }
        for n in 1..=KEYS.len() {
            let mut a = Locals::default();
            a.extend(
                KEYS[..n]
                    .iter()
                    .enumerate()
                    .map(|(i, &key)| (key, Data::Abstract(i))),
            );
            let b = a.clone();
            let mut c = b.clone();
            let entries: Vec<_> = b.iter().map(|(k, v)| (k, number(v))).collect();
            assert!(shared(&a, &c));
            for v in c.values_mut() {
                *v = Data::Abstract(number(v) + 10);
            }
            assert!(!shared(&a, &c) && shared(&a, &b));
            let moved: Vec<_> = a.into_entries().map(|(k, v)| (k, number(&v))).collect();
            assert!(
                entries
                    .iter()
                    .copied()
                    .eq(moved.iter().map(|(k, v)| (k.as_str(), *v)))
            );
            for (k, v) in entries {
                assert_eq!(number(b.get(k).unwrap()), v);
                assert_eq!(number(c.get(k).unwrap()), v + 10);
            }
        }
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
