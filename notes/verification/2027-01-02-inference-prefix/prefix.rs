// Ordered histories for the archive experiment. Keep all untracked mutable
// access behind a version change, including clones and bulk replacement.
use std::cell::{OnceCell, Ref, RefCell};
use std::collections::HashMap;
use std::hash::Hash;
use std::rc::Rc;

#[derive(Default)]
struct Version(OnceCell<Rc<()>>);

impl Version {
    fn id(&self) -> &Rc<()> {
        self.0.get_or_init(|| Rc::new(()))
    }
}

pub struct Keys<K> {
    map: RefCell<HashMap<K, u64>>,
    version: Version,
}

impl<K> From<RefCell<HashMap<K, u64>>> for Keys<K> {
    fn from(map: RefCell<HashMap<K, u64>>) -> Self {
        Self {
            map,
            version: Version::default(),
        }
    }
}

impl<K> Default for Keys<K> {
    fn default() -> Self {
        RefCell::new(HashMap::new()).into()
    }
}

impl<K: Clone> Clone for Keys<K> {
    fn clone(&self) -> Self {
        self.map.clone().into()
    }
}

impl<K: Clone + Eq + Hash> Keys<K> {
    pub fn borrow(&self) -> Ref<'_, HashMap<K, u64>> {
        self.map.borrow()
    }

    // The sole mutation which preserves the proof for the previous cut.
    pub fn bind(&self, key: &K) -> u64 {
        let mut keys = self.map.borrow_mut();
        let fresh = u64::MAX - keys.len() as u64;
        *keys.entry(key.clone()).or_insert(fresh)
    }

    pub fn get_mut(&mut self) -> &mut HashMap<K, u64> {
        self.version.0.take();
        self.map.get_mut()
    }

    pub fn merge(&mut self, source: &Self) {
        let keys = source.borrow();
        if !keys.is_empty() {
            self.get_mut()
                .extend(keys.iter().map(|(k, v)| (k.clone(), *v)));
        }
    }
}

pub struct Origins<O> {
    values: Vec<O>,
    version: Version,
}

impl<O> Default for Origins<O> {
    fn default() -> Self {
        Self {
            values: Vec::new(),
            version: Version::default(),
        }
    }
}

impl<O> Origins<O> {
    pub fn push(&mut self, value: O) {
        self.values.push(value);
    }
}

impl<O> std::ops::Deref for Origins<O> {
    type Target = [O];
    fn deref(&self) -> &[O] {
        &self.values
    }
}

#[derive(Default, Clone, Copy, Debug, PartialEq, Eq)]
pub struct End {
    pub keys: usize,
    pub origins: usize,
}

impl End {
    pub fn now<K: Clone + Hash + Eq, O>(keys: &Keys<K>, origins: &Origins<O>) -> Self {
        Self {
            keys: keys.borrow().len(),
            origins: origins.len(),
        }
    }
}

#[derive(Default)]
pub struct Cursor {
    last: Option<(Rc<()>, Rc<()>, End)>,
    broken: bool,
}

impl Cursor {
    // Return the validated prefix length. A recording session which saw
    // a reset cannot reconstruct all earlier cuts from the final tables.
    pub fn advance<K, O>(&mut self, keys: &Keys<K>, origins: &Origins<O>, end: End) -> End {
        let a = keys.version.id();
        let b = origins.version.id();
        if let Some((x, y, n)) = &mut self.last {
            if Rc::ptr_eq(a, x)
                && Rc::ptr_eq(b, y)
                && n.keys <= end.keys
                && n.origins <= end.origins
            {
                return std::mem::replace(n, end);
            }
            self.broken = true;
        }
        self.last = Some((a.clone(), b.clone(), end));
        End::default()
    }

    // Late additions in the last SCC are outside the last pre-solve end.
    pub fn seal<K: Eq + Hash + Clone, O: Clone>(
        &mut self,
        keys: &Keys<K>,
        origins: &Origins<O>,
    ) -> Option<Tables<K, O>> {
        let end = self.advance(keys, origins, End::now(keys, origins));
        if self.broken {
            return None;
        }
        let map = keys.borrow();
        let mut slots = vec![None; end.keys];
        for (node, id) in map.iter() {
            let i = usize::try_from(u64::MAX - id).ok()?;
            if let Some(slot) = slots.get_mut(i) {
                if slot.replace(node).is_some() {
                    return None;
                }
            }
        }
        Some(Tables {
            keys: slots
                .into_iter()
                .map(|node| node.cloned())
                .collect::<Option<_>>()?,
            origins: origins[..end.origins].to_vec(),
        })
    }
}

pub struct Tables<K, O> {
    pub keys: Vec<K>,
    pub origins: Vec<O>,
}

impl<K: Eq + Hash + Clone, O: Eq> Tables<K, O> {
    pub fn compare(
        &self,
        from: End,
        expected: End,
        keys: &Keys<K>,
        origins: &Origins<O>,
    ) -> [bool; 2] {
        let map = keys.borrow();
        // Each key has a distinct number. Equality of cardinalities rules
        // out an extra key after all expected key/number pairs were found.
        let k = map.len() == expected.keys
            && (from.keys..expected.keys)
                .all(|i| map.get(&self.keys[i]) == Some(&(u64::MAX - i as u64)));
        let o = origins.len() == expected.origins
            && origins[from.origins..] == self.origins[from.origins..expected.origins];
        [k, o]
    }
}
