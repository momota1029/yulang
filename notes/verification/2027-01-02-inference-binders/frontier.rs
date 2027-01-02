// Installed as a child of prefix. A frontier belongs to one accepted
// cut of one immutable history. Untracked map mutations invalidate it.
use super::*;
use std::cell::Cell;
use std::collections::HashSet;

pub struct Frontier {
    version: Rc<()>,
    checked: Cell<usize>,
}

impl Frontier {
    pub fn at_cut<K: Clone + Hash + Eq>(keys: &Keys<K>) -> Self {
        Self {
            version: keys.version.id().clone(),
            checked: Cell::new(keys.borrow().len()),
        }
    }

    pub fn current<K>(&self, keys: &Keys<K>) -> bool {
        Rc::ptr_eq(&self.version, keys.version.id())
    }

    // The cut has already matched. Verify *all* intervening bindings,
    // including those from misses and failed or unrecorded components.
    pub fn accepts<K: Clone + Hash + Eq>(
        &self,
        keys: &Keys<K>,
        saved: &[K],
        before: usize,
        end: usize,
    ) -> bool {
        let from = self.checked.get();
        if !self.current(keys) || from > before || before > end || end > saved.len() {
            return false;
        }
        let map = keys.borrow();
        if map.len() != before
            || !(from..before).all(|i| map.get(&saved[i]) == Some(&(u64::MAX - i as u64)))
        {
            return false;
        }
        self.checked.set(before);
        let new = &saved[before..end];
        if new.iter().any(|k| map.contains_key(k)) {
            return false;
        }
        // Sealed tables come from unique map entries. Check even a
        // malformed suffix before writing the first key.
        if new.len() <= 8 {
            new.iter().enumerate().all(|(i, k)| !new[..i].contains(k))
        } else {
            let mut seen = HashSet::with_capacity(new.len());
            new.iter().all(|k| seen.insert(k))
        }
    }

    // Recheck after all the other guards. Only bind() can run after
    // validation, with no intervening source evaluation or callback.
    pub fn commit<K: Clone + Hash + Eq>(
        &self,
        keys: &Keys<K>,
        saved: &[K],
        before: usize,
        end: usize,
    ) -> bool {
        if !self.accepts(keys, saved, before, end) {
            return false;
        }
        for (offset, k) in saved[before..end].iter().enumerate() {
            assert_eq!(keys.bind(k), u64::MAX - (before + offset) as u64);
        }
        self.checked.set(end);
        true
    }
}

pub fn exact<K: Clone + Hash + Eq>(keys: &Keys<K>, saved: &[K], before: usize, end: usize) -> bool {
    let map = keys.borrow();
    before <= end
        && end <= saved.len()
        && map.len() == before
        && saved[..before]
            .iter()
            .enumerate()
            .all(|(i, k)| map.get(k) == Some(&(u64::MAX - i as u64)))
        && saved[before..end].iter().all(|k| !map.contains_key(k))
        && saved[before..end].iter().collect::<HashSet<_>>().len() == end - before
}

impl<K: Clone + Hash + Eq> Keys<K> {
    pub fn observe_bind(&self, key: &K) -> (u64, bool) {
        let n = self.borrow().len();
        let id = self.bind(key);
        (id, self.borrow().len() != n)
    }
}
