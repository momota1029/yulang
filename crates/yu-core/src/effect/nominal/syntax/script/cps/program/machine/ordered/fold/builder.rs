//! One private AVL path per touched key. An edge either borrows a subtree
//! of the input or indexes a unique mutable node. Rotations move edges
//! without allocating, and only the touched nodes need encoding at the end.
use super::*;
use arrayvec::ArrayVec;

pub(super) struct Builder<'a> {
    layout: &'a Layout<'a>,
    root: Link<'a>,
    nodes: Vec<Node<'a>>,
}

#[derive(Clone, Copy)]
enum Link<'a> {
    Shared(&'a V),
    Local(usize),
}

struct Node<'a> {
    height: i64,
    size: i64,
    key: V,
    value: V,
    children: [Link<'a>; 2],
}

// walk_budget bounds a single edit, including the last empty node.
// Materialize a private intermediate root before another path could
// exceed the buffer limit. The caller retains the original seed.
const PATH: usize = 64;
const CAPACITY: usize = 1 << 15;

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
        let mut path = ArrayVec::<(usize, usize), PATH>::new();
        let mut link = self.root;
        loop {
            budget = budget.checked_sub(1)?;
            let i = match link {
                Link::Local(i) => i,
                Link::Shared(v) if self.layout.empty(v) => break,
                Link::Shared(v) => {
                    let branch = self.layout.node(v)?;
                    let i = self.nodes.len();
                    self.nodes.push(Node {
                        height: branch.height,
                        size: branch.size,
                        key: branch.item.0.clone(),
                        value: branch.item.1.clone(),
                        children: [Link::Shared(branch.left), Link::Shared(branch.right)],
                    });
                    if let Some(&(parent, side)) = path.last() {
                        self.nodes[parent].children[side] = Link::Local(i);
                    } else {
                        self.root = Link::Local(i);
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
        let mut child = self.nodes.len();
        self.nodes.push(Node {
            height: 1,
            size: 1,
            key,
            value: value(None)?,
            children: [link; 2],
        });
        // Once a subtree's height is unchanged (including after a
        // rotation), higher ancestors can only gain one in size.
        let mut taller = true;
        while let Some((parent, side)) = path.pop() {
            let n = &mut self.nodes[parent];
            n.children[side] = Link::Local(child);
            if taller {
                let previous = n.height;
                child = self.balance(parent)?;
                taller = self.nodes[child].height != previous;
            } else {
                n.size = n.size.checked_add(1)?;
                child = parent;
            }
        }
        self.root = Link::Local(child);
        Some(())
    }

    pub(super) fn finish(self) -> V {
        self.encode(self.root)
    }

    fn encode(&self, link: Link<'_>) -> V {
        match link {
            Link::Shared(v) => v.clone(),
            Link::Local(i) => {
                let n = &self.nodes[i];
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

    fn metrics(&self, link: Link<'_>) -> Option<(i64, i64)> {
        match link {
            Link::Shared(v) => self.layout.metrics(v),
            Link::Local(i) => Some((self.nodes[i].height, self.nodes[i].size)),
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
        let grandchildren = self.nodes[child].children;
        if self.metrics(grandchildren[side])?.0 < self.metrics(grandchildren[1 - side])?.0 {
            let pivot = self.rotate(child, 1 - side)?;
            self.nodes[i].children[side] = Link::Local(pivot);
        }
        self.rotate(i, side)
    }

    fn rotate(&mut self, i: usize, side: usize) -> Option<usize> {
        let Link::Local(j) = self.nodes[i].children[side] else {
            return None;
        };
        self.nodes[i].children[side] = self.nodes[j].children[1 - side];
        self.nodes[j].children[1 - side] = Link::Local(i);
        self.refresh(i)?;
        self.refresh(j)?;
        Some(j)
    }
}

#[cfg(test)]
mod tests;
