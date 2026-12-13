//! A cursor is an optional acceleration of a pure lookup. After a loop
//! restart or resumption, check both identity and index. On a miss, seek
//! directly to the requested leaf and rebuild the pending right branches.
use super::{List, Node, Value};
use std::{
    collections::HashMap,
    rc::{Rc, Weak},
};

#[derive(Default)]
pub(in super::super) struct Walks(HashMap<usize, Cursor>);

impl Walks {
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
