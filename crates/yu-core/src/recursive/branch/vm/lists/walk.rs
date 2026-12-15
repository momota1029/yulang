//! A cursor is an optional acceleration of a pure lookup. After a loop
//! restart or resumption, check both identity and index. On a miss, seek
//! directly to the requested leaf and rebuild the pending right branches.
use super::{List, Node, Value};
use std::{
    collections::HashMap,
    rc::{Rc, Weak},
};

#[derive(Default)]
pub(in super::super) struct Walks(HashMap<usize, Cursor>, HashMap<usize, Offsets>);

#[derive(Default)]
struct Offsets {
    root: Weak<Node>,
    next: usize,
    start: usize,
}

impl Walks {
    // Length columns are immutable. On a jump or a resumed snapshot
    // with another identity, recompute the prefix from the start.
    pub(super) fn segment(
        &mut self,
        slot: usize,
        sizes: &List,
        pos: usize,
    ) -> Option<(usize, usize)> {
        let cursor = self.1.entry(slot).or_default();
        let root = sizes.0.as_ref()?;
        if cursor.root.as_ptr() != Rc::as_ptr(root) || pos < cursor.next {
            *cursor = Offsets {
                root: Rc::downgrade(root),
                ..Default::default()
            };
        }
        let mut start = cursor.start;
        for (i, size) in sizes.slice().get(cursor.next..=pos)?.iter().enumerate() {
            let Value::Num(n) = size else {
                return None;
            };
            let end = start.checked_add(usize::try_from(n).ok()?)?;
            if cursor.next + i == pos {
                cursor.next = pos + 1;
                cursor.start = end;
                return Some((start, end));
            }
            start = end;
        }
        None
    }

    pub(super) fn at(&mut self, slot: usize, xs: &List, i: usize) -> Option<Value> {
        self.0.entry(slot).or_default().at(xs, i)
    }
}

// Do not keep unvisited chunks alive when leaving a loop early.
#[derive(Default)]
struct Cursor {
    root: Weak<Node>,
    pending: Vec<Weak<Node>>,
    next: usize,
    offset: usize,
}

impl Cursor {
    fn at(&mut self, xs: &List, i: usize) -> Option<Value> {
        let root = xs.0.as_ref()?;
        let (mut node, mut offset) = if self.next == i && self.root.as_ptr() == Rc::as_ptr(root) {
            (self.pending.pop()?.upgrade()?, self.offset)
        } else {
            self.pending.clear();
            self.root = Rc::downgrade(root);
            (root.clone(), i)
        };
        loop {
            match node.as_ref() {
                Node::Leaf(items) => {
                    let v = items.get(offset)?.clone();
                    self.next = i + 1;
                    self.offset = 0;
                    if offset + 1 < items.len() {
                        self.pending.push(Rc::downgrade(&node));
                        self.offset = offset + 1;
                    }
                    return Some(v);
                }
                Node::Link { left, right, .. } => {
                    let n = left.len();
                    let r = right.0.as_ref()?;
                    if offset < n {
                        self.pending.push(Rc::downgrade(r));
                        node = left.0.as_ref()?.clone();
                    } else {
                        offset -= n;
                        node = r.clone();
                    }
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fatal::Indexed;

    #[test]
    fn variable_rows_keep_offsets_after_rewind_and_switch() {
        let sizes =
            |ns: [usize; 4]| List::leaf(ns.into_iter().map(|n| Value::Num(n.into())).collect());
        let a = sizes([1, 0, 2, 1]);
        let b = sizes([0, 3, 0, 0]);
        let mut walks = Walks::default();
        for (source, index, expected) in [
            (&a, 0, (0, 1)),
            (&a, 2, (1, 3)),
            (&a, 1, (1, 1)),
            (&b, 2, (3, 3)),
            (&a, 3, (3, 4)),
            (&b, 0, (0, 0)),
        ] {
            assert_eq!(walks.segment(0, source, index), Some(expected));
        }
    }

    #[test]
    fn a_resumed_walk_can_rewind_jump_or_switch_its_input() {
        let a = List::leaf(vec![Value::Bit(false), Value::Bit(true), Value::Bit(true)]);
        let b = List::leaf(vec![Value::Bit(false)]);
        let l = a.append(&b).unwrap().append(&a).unwrap();
        let r = b.append(&a).unwrap().append(&a).unwrap();
        let mut walk = Cursor::default();
        for xs in [&l, &r, &l] {
            for i in [2, 3, 4, 0, 1, 4, 5, 6, 0, 1, 2, 3, 4, 5, 6, 0, 1] {
                assert_eq!(walk.at(xs, i).as_ref(), xs.get(i));
            }
        }
    }
}
