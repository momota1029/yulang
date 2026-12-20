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
    pub(super) fn leaves(&self) -> impl Iterator<Item = &Node> {
        let mut pending = Vec::new();
        let mut next = self.0.as_deref();
        std::iter::from_fn(move || {
            loop {
                match next.take().or_else(|| pending.pop())? {
                    x @ (Node::One(_) | Node::Floats(_) | Node::Lines(_) | Node::Leaf(_)) => {
                        return Some(x);
                    }
                    Node::Link { left, right, .. } => {
                        pending.push(right.0.as_deref()?);
                        next = left.0.as_deref();
                    }
                }
            }
        })
    }

    pub(super) fn chunks(&self) -> impl Iterator<Item = &[Value]> {
        self.leaves().map(Node::chunk)
    }
}

impl Node {
    pub(super) fn chunk(&self) -> &[Value] {
        match self {
            Node::One(v) => std::slice::from_ref(v),
            Node::Leaf(items) => items.as_ref(),
            Node::Floats(xs) => xs.view(),
            Node::Lines(xs) => xs.values(),
            Node::Link { .. } => unreachable!("only leaves are visited"),
        }
    }
}
