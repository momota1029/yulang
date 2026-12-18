//! Compare the logical sequence, without materializing either flat cache.
use super::{List, Node, Value};
use std::rc::Rc;

impl List {
    pub(super) fn equal_ints(&self, other: &Self) -> bool {
        if self.len() != other.len() {
            return false;
        }
        if let (Some(a), Some(b)) = (&self.0, &other.0)
            && Rc::ptr_eq(a, b)
        {
            return true;
        }
        self.chunks().flatten().eq(other.chunks().flatten())
    }

    // Links contain two nonempty children. Retain only pending right
    // branches so a deep append chain does not grow the native stack.
    pub(super) fn chunks(&self) -> impl Iterator<Item = &[Value]> {
        let mut pending = Vec::new();
        let mut next = self.0.as_deref();
        std::iter::from_fn(move || {
            loop {
                match next.take().or_else(|| pending.pop())? {
                    Node::One(v) => return Some(std::slice::from_ref(v)),
                    Node::Leaf(items) => return Some(items.as_ref()),
                    Node::Link { left, right, .. } => {
                        pending.push(right.0.as_deref()?);
                        next = left.0.as_deref();
                    }
                }
            }
        })
    }
}
