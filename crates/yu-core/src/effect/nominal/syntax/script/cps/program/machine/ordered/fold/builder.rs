//! One private AVL path per touched key. An edge either borrows a subtree
//! of the input or indexes a unique mutable node. Rotations move edges
//! without allocating, and only the touched nodes need encoding at the end.
use super::*;
use arrayvec::ArrayVec;

pub(super) struct Builder<'a, T = V, S = &'a V> {
    layout: &'a Layout<'a>,
    root: Link<S>,
    nodes: Vec<Node<T, S>>,
}

#[derive(Clone, Copy)]
enum Link<S> {
    Shared(S),
    Local(u16),
}

struct Node<T, S> {
    height: i64,
    size: i64,
    key: T,
    value: T,
    children: [Link<S>; 2],
}

// walk_budget bounds a single edit, including the last empty node.
// Materialize a private intermediate root before another path could
// exceed the buffer limit. The caller retains the original seed.
const PATH: usize = 64;
pub(super) const CAPACITY: usize = 1 << 15;
const _: () = assert!(CAPACITY <= u16::MAX as usize);
type Path = ArrayVec<(usize, usize), PATH>;

impl<'a> Builder<'a> {
    pub(super) fn new(layout: &'a Layout<'a>, seed: &'a V) -> Self {
        Self {
            layout,
            root: Link::Shared(seed),
            nodes: Vec::new(),
        }
    }

    pub(super) fn full(&self) -> bool {
        self.nodes.len() > CAPACITY - PATH
    }

    pub(super) fn insert_pairs<'r>(
        &mut self,
        rows: &'r [[i64; 2]],
        key: usize,
        value: usize,
        order: Ordering,
        budget: usize,
    ) -> Option<&'r [[i64; 2]]> {
        for (i, pair) in rows.iter().enumerate() {
            self.apply(V::Small(pair[key]), order, budget, |_| {
                Some(V::Small(pair[value]))
            })?;
            if self.full() {
                return Some(&rows[i + 1..]);
            }
        }
        Some(&[])
    }

    pub(super) fn apply(
        &mut self,
        key: V,
        order: Ordering,
        mut budget: usize,
        value: impl FnOnce(Option<&V>) -> Option<V>,
    ) -> Option<()> {
        let query = Query::new(&key)?;
        let mut path = Path::new();
        let mut link = self.root;
        loop {
            budget = budget.checked_sub(1)?;
            let i = match link {
                Link::Local(i) => i as usize,
                Link::Shared(v) if self.layout.empty(v) => break,
                Link::Shared(v) => {
                    let branch = self.layout.node(v)?;
                    let i = self.nodes.len();
                    if i >= CAPACITY {
                        return None;
                    }
                    self.nodes.push(Node {
                        height: branch.height,
                        size: branch.size,
                        key: branch.item.0.clone(),
                        value: branch.item.1.clone(),
                        children: [Link::Shared(branch.left), Link::Shared(branch.right)],
                    });
                    if let Some(&(parent, side)) = path.last() {
                        self.nodes[parent].children[side] = Link::Local(i as u16);
                    } else {
                        self.root = Link::Local(i as u16);
                    }
                    i
                }
            };
            let node = &mut self.nodes[i];
            let direction = query.compare(&node.key)?;
            if direction == Equal {
                // OrderedTree.Update.change_exact. A hit preserves both metrics.
                node.value = value(Some(&node.value))?;
                node.key = key;
                return Some(());
            }
            let side = usize::from(direction != order);
            path.try_push((i, side)).ok()?;
            link = node.children[side];
        }
        self.add(&mut path, key, value(None)?, link)
    }

    pub(super) fn finish(self) -> V {
        self.encode(self.root)
    }

    fn encode(&self, link: Link<&V>) -> V {
        match link {
            Link::Shared(v) => v.clone(),
            Link::Local(i) => {
                let n = &self.nodes[i as usize];
                self.layout.make(
                    n.height,
                    n.size,
                    (&n.key, &n.value),
                    self.encode(n.children[0]),
                    self.encode(n.children[1]),
                )
            }
        }
    }
}

// A tree built from an empty root has no borrowed non-empty subtrees.
// Its leaves need no pointer, and its entries can remain machine words.
// Use exactly the same insertion repair and rotation rules as a shared tree.
impl<'a> Builder<'a, i64, ()> {
    pub(super) fn fresh(
        layout: &'a Layout<'a>,
        empty: &V,
        rows: &[[i64; 2]],
        key: usize,
        value: usize,
        order: Ordering,
        budget: usize,
    ) -> Option<V> {
        let mut tree = Self {
            layout,
            root: Link::Shared(()),
            nodes: Vec::new(),
        };
        for pair in rows {
            tree.put(pair[key], pair[value], order, budget)?;
        }
        Some(tree.encode_words(tree.root, empty))
    }

    fn put(&mut self, key: i64, value: i64, order: Ordering, mut budget: usize) -> Option<()> {
        let mut path = Path::new();
        let mut link = self.root;
        loop {
            budget = budget.checked_sub(1)?;
            let Link::Local(i) = link else {
                return self.add(&mut path, key, value, link);
            };
            let node = &mut self.nodes[i as usize];
            let direction = key.cmp(&node.key);
            if direction == Equal {
                node.value = value;
                return Some(());
            }
            let side = usize::from(direction != order);
            path.try_push((i as usize, side)).ok()?;
            link = node.children[side];
        }
    }

    fn encode_words(&self, link: Link<()>, empty: &V) -> V {
        let Link::Local(i) = link else {
            return empty.clone();
        };
        let n = &self.nodes[i as usize];
        V::tagged_six(
            self.layout.node.clone(),
            [
                V::Small(n.height),
                V::Small(n.size),
                V::Small(n.key),
                V::Small(n.value),
                self.encode_words(n.children[0], empty),
                self.encode_words(n.children[1], empty),
            ],
        )
    }
}

pub(super) trait Leaf: Copy {
    fn metrics(self, layout: &Layout<'_>) -> Option<(i64, i64)>;
}
impl Leaf for () {
    fn metrics(self, _: &Layout<'_>) -> Option<(i64, i64)> {
        Some((0, 0))
    }
}
impl Leaf for &V {
    fn metrics(self, layout: &Layout<'_>) -> Option<(i64, i64)> {
        layout.metrics(self)
    }
}

impl<T, S: Leaf> Builder<'_, T, S> {
    fn add(&mut self, path: &mut Path, key: T, value: T, link: Link<S>) -> Option<()> {
        let mut child = self.nodes.len();
        if child >= CAPACITY {
            return None;
        }
        self.nodes.push(Node {
            height: 1,
            size: 1,
            key,
            value,
            children: [link; 2],
        });
        // Once a subtree's height is unchanged (including after a
        // rotation), higher ancestors can only gain one in size.
        let mut taller = true;
        while let Some((parent, side)) = path.pop() {
            let n = &mut self.nodes[parent];
            n.children[side] = Link::Local(child as u16);
            if taller {
                let previous = n.height;
                child = self.balance(parent)?;
                taller = self.nodes[child].height != previous;
            } else {
                n.size = n.size.checked_add(1)?;
                child = parent;
            }
        }
        self.root = Link::Local(child as u16);
        Some(())
    }

    fn metrics(&self, link: Link<S>) -> Option<(i64, i64)> {
        match link {
            Link::Shared(v) => v.metrics(self.layout),
            Link::Local(i) => Some((self.nodes[i as usize].height, self.nodes[i as usize].size)),
        }
    }

    fn refresh(&mut self, i: usize) -> Option<(i64, i64)> {
        let [left, right] = self.nodes[i].children;
        let (a, nl) = self.metrics(left)?;
        let (b, nr) = self.metrics(right)?;
        let n = &mut self.nodes[i];
        n.height = a.max(b).checked_add(1)?;
        n.size = nl.checked_add(nr)?.checked_add(1)?;
        Some((a, b))
    }

    fn balance(&mut self, i: usize) -> Option<usize> {
        let (a, b) = self.refresh(i)?;
        if a.abs_diff(b) <= 1 {
            return Some(i);
        }
        // Insertion can only unbalance the path just extended, so
        // both rotation pivots must already be private.
        let side = usize::from(a < b);
        let Link::Local(child) = self.nodes[i].children[side] else {
            return None;
        };
        let child = child as usize;
        let grandchildren = self.nodes[child].children;
        if self.metrics(grandchildren[side])?.0 < self.metrics(grandchildren[1 - side])?.0 {
            let pivot = self.rotate(child, 1 - side)?;
            self.nodes[i].children[side] = Link::Local(pivot as u16);
        }
        self.rotate(i, side)
    }

    fn rotate(&mut self, i: usize, side: usize) -> Option<usize> {
        let Link::Local(j) = self.nodes[i].children[side] else {
            return None;
        };
        let j = j as usize;
        self.nodes[i].children[side] = self.nodes[j].children[1 - side];
        self.nodes[j].children[1 - side] = Link::Local(i as u16);
        self.refresh(i)?;
        self.refresh(j)?;
        Some(j)
    }
}

#[cfg(test)]
mod tests;
