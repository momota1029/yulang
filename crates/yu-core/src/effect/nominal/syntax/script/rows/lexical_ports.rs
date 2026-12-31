//! A forkable lexical environment for source inference, including
//! suspended defaults. Separator keys are lower bounds. Erasing a name
//! never moves a boundary. See Yulang.LexicalPorts.
use super::Id;
use smallvec::SmallVec;
use smol_str::SmolStr;
use std::rc::Rc;

type Link = Rc<Page>;
type Entries = SmallVec<[(SmolStr, Id); 6]>;
type Children = SmallVec<[(SmolStr, Link); 5]>;

#[derive(Clone)]
enum Page {
    // Reserve the last slot for overflow. A split can then move the
    // upper half into its own page without a temporary allocation.
    Leaf(Entries),
    Branch(Link, Children),
}

#[derive(Default, Clone)]
pub(super) struct LexicalPorts {
    root: Option<Link>,
    len: usize,
}

impl LexicalPorts {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn clear(&mut self) {
        *self = Self::default();
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn get(&self, name: &str) -> Option<&Id> {
        let mut page = self.root.as_deref()?;
        loop {
            match page {
                Page::Leaf(entries) => {
                    return entries.iter().find(|(k, _)| k == name).map(|(_, v)| v);
                }
                Page::Branch(first, children) => {
                    page = match select(children, name) {
                        0 => first,
                        i => &children[i - 1].1,
                    };
                }
            }
        }
    }

    pub fn contains_key(&self, key: &str) -> bool {
        self.get(key).is_some()
    }

    pub fn insert(&mut self, key: impl AsRef<str>, port: Id) -> Option<Id> {
        let root = self
            .root
            .get_or_insert_with(|| Rc::new(Page::Leaf(Entries::new())));
        let mut old = None;
        if let Some(right) = Rc::make_mut(root).bind(key.as_ref(), port, &mut old) {
            let mut children = Children::new();
            children.push(right);
            *root = Rc::new(Page::Branch(Rc::clone(root), children));
        }
        self.len += usize::from(old.is_none());
        old
    }

    pub fn remove(&mut self, key: &str) {
        // Hiding a spelling absent from this scope need not copy any page.
        if !self.contains_key(key) {
            return;
        }
        self.len -= 1;
        if self.len == 0 {
            self.root = None;
            return;
        }
        let mut page = self.root.as_mut().unwrap();
        loop {
            match Rc::make_mut(page) {
                Page::Leaf(entries) => {
                    entries.retain(|(k, _)| k != key);
                    return;
                }
                Page::Branch(first, children) => {
                    page = match select(children, key) {
                        0 => first,
                        i => &mut children[i - 1].1,
                    };
                }
            }
        }
    }

    pub fn iter(&self) -> impl Iterator<Item = (&str, &Id)> {
        let mut it = EntriesIter::default();
        if let Some(page) = self.root.as_deref() {
            it.descend(page);
        }
        it
    }

    pub fn values(&self) -> impl Iterator<Item = &Id> {
        self.iter().map(|(_, v)| v)
    }
}

fn select(children: &Children, key: &str) -> usize {
    children.partition_point(|(lower, _)| lower.as_str() <= key)
}

impl Page {
    // Return the new right sibling and its separator to the parent.
    fn bind(&mut self, key: &str, port: Id, old: &mut Option<Id>) -> Option<(SmolStr, Link)> {
        match self {
            Self::Leaf(entries) => {
                let i = entries.partition_point(|(k, _)| k.as_str() < key);
                if let Some((name, value)) = entries.get_mut(i)
                    && name == key
                {
                    *old = Some(std::mem::replace(value, port));
                    return None;
                }
                entries.insert(i, (SmolStr::new(key), port));
                if entries.len() < entries.inline_size() {
                    return None;
                }
                let right: Entries = entries.drain(entries.len() / 2..).collect();
                Some((right[0].0.clone(), Rc::new(Self::Leaf(right))))
            }
            Self::Branch(first, children) => {
                let i = select(children, key);
                let child = match i {
                    0 => first,
                    _ => &mut children[i - 1].1,
                };
                let new = Rc::make_mut(child).bind(key, port, old)?;
                children.insert(i, new);
                if children.len() < children.inline_size() {
                    return None;
                }
                let mut tail = children.drain(children.len() / 2..);
                let (lower, child) = tail.next().unwrap();
                Some((lower, Rc::new(Self::Branch(child, tail.collect()))))
            }
        }
    }
}

#[derive(Default)]
struct EntriesIter<'a> {
    stack: SmallVec<[&'a [(SmolStr, Link)]; 3]>,
    leaf: &'a [(SmolStr, Id)],
}

impl<'a> EntriesIter<'a> {
    fn descend(&mut self, mut page: &'a Page) {
        loop {
            match page {
                Page::Leaf(entries) => {
                    self.leaf = entries;
                    return;
                }
                Page::Branch(first, children) => {
                    self.stack.push(children);
                    page = first;
                }
            }
        }
    }
}

impl<'a> Iterator for EntriesIter<'a> {
    type Item = (&'a str, &'a Id);

    fn next(&mut self) -> Option<Self::Item> {
        loop {
            if let Some(((name, port), rest)) = self.leaf.split_first() {
                self.leaf = rest;
                return Some((name, port));
            }
            let ((_, child), tail) = self.stack.pop()?.split_first()?;
            if !tail.is_empty() {
                self.stack.push(tail);
            }
            self.descend(child);
        }
    }
}

impl<N: AsRef<str>, const K: usize> From<[(N, Id); K]> for LexicalPorts {
    fn from(values: [(N, Id); K]) -> Self {
        values.into_iter().collect()
    }
}

impl<N: AsRef<str>> FromIterator<(N, Id)> for LexicalPorts {
    fn from_iter<I: IntoIterator<Item = (N, Id)>>(iter: I) -> Self {
        let mut env = Self::new();
        env.extend(iter);
        env
    }
}

impl<N: AsRef<str>> Extend<(N, Id)> for LexicalPorts {
    fn extend<I: IntoIterator<Item = (N, Id)>>(&mut self, iter: I) {
        for (name, port) in iter {
            self.insert(name, port);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::{BTreeMap, HashSet};

    // Every entry must be routed to the leaf containing it. Include
    // empty pages, repeated spelling prefixes and non-ASCII keys.
    fn check_page(node: &Link, lo: Option<&str>, hi: Option<&str>) -> usize {
        let inside = |key: &str| lo.is_none_or(|k| k <= key) && hi.is_none_or(|k| key < k);
        match &**node {
            Page::Leaf(xs) => {
                assert!(xs.len() < xs.inline_size());
                assert!(xs.iter().all(|(key, _)| inside(key)));
                assert!(xs.windows(2).all(|p| p[0].0 < p[1].0));
                0
            }
            Page::Branch(first, xs) => {
                assert!(!xs.is_empty() && xs.len() < xs.inline_size());
                let mut last = hi;
                let mut height = None;
                for (key, child) in xs.iter().rev() {
                    assert!(inside(key));
                    assert!(last.is_none_or(|end| key.as_str() < end));
                    let h = check_page(child, Some(key), last);
                    assert_eq!(*height.get_or_insert(h), h);
                    last = Some(key);
                }
                let h = check_page(first, lo, last);
                assert_eq!(height, Some(h));
                h + 1
            }
        }
    }

    fn check(env: &LexicalPorts, map: &BTreeMap<String, Id>) {
        assert_eq!(env.len(), map.len());
        assert_eq!(env.root.is_none(), map.is_empty());
        assert!(env.iter().eq(map.iter().map(|(k, v)| (k.as_str(), v))));
        if let Some(root) = &env.root {
            check_page(root, None, None);
        }
        for (k, v) in map {
            assert_eq!(env.get(k), Some(v));
        }
    }

    #[test]
    fn forks_match_independent_flat_scopes() {
        let mut seed = 23981u32;
        let mut next = || {
            seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
            (seed >> 8) as usize
        };
        let key = |i| {
            format!(
                "{}変数{i}",
                ["", "$", "&", "shared_long_prefix_for_stored_identifiers_"][i % 4]
            )
        };
        let mut scopes = vec![(LexicalPorts::new(), BTreeMap::new()); 16];
        for value in 0..16384 {
            let s = next() % scopes.len();
            if next() % 7 == 0 {
                scopes[s] = scopes[next() % scopes.len()].clone();
            }
            let (env, map) = &mut scopes[s];
            let name = key(next() % 96);
            if next() % 3 == 0 {
                env.remove(&name);
                map.remove(&name);
                assert!(!env.contains_key(&name));
            } else {
                assert_eq!(env.insert(&name, value), map.insert(name, value));
            }
            if value % 47 == 0 {
                check(env, map);
            }
        }
        for (env, map) in &scopes {
            check(env, map);
        }
    }

    fn pages(env: &LexicalPorts) -> HashSet<*const Page> {
        fn walk(node: &Link, out: &mut HashSet<*const Page>) {
            assert!(out.insert(Rc::as_ptr(node)));
            if let Page::Branch(first, rest) = &**node {
                walk(first, out);
                for (_, child) in rest {
                    walk(child, out);
                }
            }
        }
        let mut out = HashSet::new();
        walk(env.root.as_ref().unwrap(), &mut out);
        out
    }

    #[test]
    fn a_single_rebinding_copies_only_the_search_path() {
        let base: LexicalPorts = (0..4096).map(|i| (format!("v{i:05}"), i)).collect();
        let root = base.root.as_ref().unwrap();
        let h = check_page(root, None, None);
        let original = pages(&base);
        let mut branch = base.clone();
        assert!(Rc::ptr_eq(root, branch.root.as_ref().unwrap()));
        assert_eq!(branch.insert("v02048", 99), Some(2048));
        let changed = pages(&branch);
        assert_eq!(changed.difference(&original).count(), h + 1);
        assert_eq!(base.get("v02048"), Some(&2048));
        assert_eq!(branch.get("v02048"), Some(&99));
        branch.remove("not_present");
        assert_eq!(changed, pages(&branch));
        for i in 1..4096 {
            branch.remove(&format!("v{i:05}"));
        }
        assert!(branch.iter().eq([("v00000", &0)]));
        for i in (1..4096).rev() {
            branch.insert(format!("v{i:05}"), i);
        }
        assert!(branch.iter().eq(base.iter()));
        check_page(branch.root.as_ref().unwrap(), None, None);
        branch.clear();
        check(&branch, &BTreeMap::new());
        assert_eq!(base.len(), 4096);
    }
}
