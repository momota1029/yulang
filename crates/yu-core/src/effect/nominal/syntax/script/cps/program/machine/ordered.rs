//! Strict scalar orders on the bundled std::data::map. Keep the library's
//! enum representation, keys, successor choice and rotation direction. An
//! unsuccessful attempt has only built private nodes. The checked library
//! body can still consume the original arguments and perform all effects.
use super::*;
use std::cmp::Ordering::{self, Equal};

mod fold;
mod lower;
pub(super) use lower::Key;
#[cfg(test)]
mod tests;

fn parts(m: &value::Instance) -> Option<(&V, &V)> {
    if m.layout.name.as_ref() != "std::data::map::map"
        || !matches!(m.layout.keys.as_slice(),[first,second] if first.as_ref()=="less" && second.as_ref()=="root")
    {
        return None;
    }
    let [lt, root] = m.fields.as_slice() else {
        return None;
    };
    Some((lt, root))
}

// At most one pending put/delete per edge and one drop_min per
// successor edge. Allow for a separate replace walk and the
// fixed calls to comparison, balance, grow, height and count.
fn walk_budget(depth: usize, used: usize) -> Option<usize> {
    Some((depth.checked_sub(used)?.checked_sub(12)? / 2).min(64))
}

impl<const TRACE: bool> Machine<'_, TRACE> {
    pub(super) fn ordered(&self, plan: Ordered, args: &[V]) -> Option<V> {
        let (map, lt, root, key, change) = match (plan.op, args) {
            // from_list builds the root directly without a map wrapper.
            (MapOp::Put, [lt, root, key, v]) if !v.mobile() => (None, lt, root, key, Some(v)),
            (op, [V::Struct(m, true), key, rest @ ..]) => {
                let (lt, root) = parts(m)?;
                let value = match (op, rest) {
                    (MapOp::Insert, [value]) if !value.mobile() => Some(value),
                    (MapOp::Get { .. } | MapOp::Remove, []) => None,
                    _ => return None,
                };
                (Some(m), lt, root, key, value)
            }
            _ => return None,
        };
        // Only the comparator can cross an argument boundary. Check that
        // it cannot send a request, inspect its protection or capture data.
        let order = self.scalar_order(lt)?;
        let query = Query::new(key)?;
        let layout = Layout::new(self.p, plan)?;
        let mut budget = walk_budget(self.depth, self.used)?;
        let mut path = SmallVec::<[(&V, bool); 12]>::new();
        let mut hit = false;
        let mut current = root;
        let mut result = loop {
            budget = budget.checked_sub(1)?;
            if layout.empty(current) {
                match plan.op {
                    MapOp::Get { nil, .. } => {
                        return Some(V::tagged(self.p.tags[nil as usize].clone(), None));
                    }
                    MapOp::Remove => return Some(V::Struct(map?.clone(), true)),
                    MapOp::Insert | MapOp::Put => {
                        break layout.make(1, 1, (key, change?), current.clone(), current.clone());
                    }
                }
            }
            let branch = layout.node(current)?;
            let direction = query.compare(branch.item.0)?;
            if direction == Equal {
                match plan.op {
                    MapOp::Get { just, .. } => {
                        return Some(V::tagged(
                            self.p.tags[just as usize].clone(),
                            Some(branch.item.1.clone()),
                        ));
                    }
                    MapOp::Remove => break layout.replace(branch, budget)?,
                    MapOp::Insert | MapOp::Put => {
                        hit = true;
                        break layout.make(
                            branch.height,
                            branch.size,
                            (key, change?),
                            branch.left.clone(),
                            branch.right.clone(),
                        );
                    }
                }
            }
            let left = direction == order;
            if !matches!(plan.op, MapOp::Get { .. }) {
                path.push((current, left));
            }
            current = if left { branch.left } else { branch.right };
        };
        while let Some((parent, left)) = path.pop() {
            let branch = layout.node(parent)?;
            let (l, r) = if left {
                (result, branch.right.clone())
            } else {
                (branch.left.clone(), result)
            };
            // OrderedTree.Update.change_exact: replacement changes
            // neither height nor size anywhere on the return path.
            result = if hit {
                layout.make(branch.height, branch.size, branch.item, l, r)
            } else {
                layout.balance(branch.item, l, r)?
            };
        }
        let Some(m) = map else { return Some(result) };
        Some(V::Struct(
            Rc::new(value::Instance {
                layout: m.layout.clone(),
                fields: vec![lt.clone(), result],
            }),
            true,
        ))
    }
}

enum Query<'a> {
    Integer(i64),
    Text(&'a str),
}

impl<'a> Query<'a> {
    fn new(key: &'a V) -> Option<Self> {
        match key {
            V::Small(n) => Some(Self::Integer(*n)),
            v => Some(Self::Text(v.text().ok()?)),
        }
    }

    fn compare(&self, other: &V) -> Option<Ordering> {
        match (self, other) {
            (Self::Integer(x), V::Small(y)) => Some(x.cmp(y)),
            (Self::Text(x), y) => Some((*x).cmp(y.text().ok()?)),
            _ => None,
        }
    }
}

type EntryRef<'a> = (&'a V, &'a V);

struct Layout<'a> {
    empty: &'a Arc<Tag>,
    node: &'a Arc<Tag>,
}

struct Branch<'a> {
    height: i64,
    size: i64,
    item: EntryRef<'a>,
    left: &'a V,
    right: &'a V,
}

impl<'p> Layout<'p> {
    fn new(p: &'p Program, plan: Ordered) -> Option<Self> {
        Some(Self {
            empty: p.tags.get(plan.empty as usize)?,
            node: p.tags.get(plan.node as usize)?,
        })
    }

    fn node<'a>(&self, tree: &'a V) -> Option<Branch<'a>> {
        let V::Variant(tag, false) = tree else {
            return None;
        };
        if !Arc::ptr_eq(&tag.0, self.node) {
            return None;
        }
        let V::Tuple(fields, false) = tag.1.as_ref()? else {
            return None;
        };
        let [V::Small(height), V::Small(size), key, value, left, right] = fields.as_slice() else {
            return None;
        };
        Some(Branch {
            height: *height,
            size: *size,
            item: (key, value),
            left,
            right,
        })
    }

    fn empty(&self, tree: &V) -> bool {
        matches!(tree,V::Variant(tag, false) if Arc::ptr_eq(&tag.0, self.empty) && tag.1.is_none())
    }

    fn metrics(&self, tree: &V) -> Option<(i64, i64)> {
        if self.empty(tree) {
            return Some((0, 0));
        }
        let n = self.node(tree)?;
        Some((n.height, n.size))
    }

    fn make(&self, height: i64, size: i64, (key, value): EntryRef<'_>, left: V, right: V) -> V {
        let fields = value::Components::from_vec(vec![
            V::Small(height),
            V::Small(size),
            key.clone(),
            value.clone(),
            left,
            right,
        ]);
        V::tagged(self.node.clone(), Some(V::components(fields)))
    }

    fn grow(&self, item: EntryRef<'_>, left: V, right: V) -> Option<V> {
        let (a, nl) = self.metrics(&left)?;
        let (b, nr) = self.metrics(&right)?;
        Some(self.make(
            a.max(b).checked_add(1)?,
            nl.checked_add(nr)?.checked_add(1)?,
            item,
            left,
            right,
        ))
    }

    // Mirror balance in lib/std/data/map.yu. Equal child heights take
    // the single rotation, also after removing a key.
    fn balance(&self, item: EntryRef<'_>, left: V, right: V) -> Option<V> {
        let (a, nl) = self.metrics(&left)?;
        let (b, nr) = self.metrics(&right)?;
        if a.abs_diff(b) <= 1 {
            return Some(self.make(
                a.max(b).checked_add(1)?,
                nl.checked_add(nr)?.checked_add(1)?,
                item,
                left,
                right,
            ));
        }
        if a > b {
            let l = self.node(&left)?;
            if self.metrics(l.left)?.0 < self.metrics(l.right)?.0 {
                let inner = self.node(l.right)?;
                let low = self.grow(l.item, l.left.clone(), inner.left.clone())?;
                let high = self.grow(item, inner.right.clone(), right)?;
                self.grow(inner.item, low, high)
            } else {
                let high = self.grow(item, l.right.clone(), right)?;
                self.grow(l.item, l.left.clone(), high)
            }
        } else {
            let r = self.node(&right)?;
            if self.metrics(r.right)?.0 < self.metrics(r.left)?.0 {
                let inner = self.node(r.left)?;
                let low = self.grow(item, left, inner.left.clone())?;
                let high = self.grow(r.item, inner.right.clone(), r.right.clone())?;
                self.grow(inner.item, low, high)
            } else {
                let low = self.grow(item, left, r.left.clone())?;
                self.grow(r.item, low, r.right.clone())
            }
        }
    }

    // Replace by the leftmost item of the right subtree. Neither this
    // walk nor the reconstruction may call the user's ordering function.
    fn replace(&self, branch: Branch<'_>, mut budget: usize) -> Option<V> {
        let mut current = branch.right;
        if self.empty(current) {
            return Some(branch.left.clone());
        }
        let mut path = SmallVec::<[(EntryRef<'_>, &V); 8]>::new();
        let first = loop {
            budget = budget.checked_sub(1)?;
            let next = self.node(current)?;
            if self.empty(next.left) {
                break next;
            }
            path.push((next.item, next.right));
            current = next.left;
        };
        let mut rest = first.right.clone();
        while let Some((item, right)) = path.pop() {
            rest = self.balance(item, rest, right.clone())?;
        }
        self.balance(first.item, branch.left.clone(), rest)
    }
}
