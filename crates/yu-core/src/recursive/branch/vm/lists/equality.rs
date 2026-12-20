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
        if let (Some(Node::Ints(a)), Some(Node::Ints(b))) = (self.0.as_deref(), other.0.as_deref())
        {
            return a[..] == b[..];
        }
        self.integer_items().eq(other.integer_items())
    }

    // A packed leaf and a tagged leaf can denote the same integers.
    // Preserve wide values by reference, without allocating per item.
    fn integer_items(&self) -> impl Iterator<Item = Result<i64, &Value>> {
        self.leaves().flat_map(|leaf| {
            let (items, words): (&[Value], &[i64]) = match leaf {
                Node::Ints(xs) => (&[], xs),
                _ => (leaf.chunk(), &[]),
            };
            items
                .iter()
                .map(|v| super::integers::word(v).ok_or(v))
                .chain(words.iter().copied().map(Ok))
        })
    }

    // Links contain two nonempty children. Retain only pending right
    // branches so a deep append chain does not grow the native stack.
    pub(super) fn leaves(&self) -> impl Iterator<Item = &Node> {
        let mut pending = Vec::new();
        let mut next = self.0.as_deref();
        std::iter::from_fn(move || {
            loop {
                match next.take().or_else(|| pending.pop())? {
                    x @ (Node::One(_)
                    | Node::Ints(_)
                    | Node::Floats(_)
                    | Node::Lines(_)
                    | Node::Leaf(_)) => {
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
            Node::Ints(xs) => xs.view(),
            Node::Floats(xs) => xs.view(),
            Node::Lines(xs) => xs.values(),
            Node::Link { .. } => unreachable!("only leaves are visited"),
        }
    }
}
