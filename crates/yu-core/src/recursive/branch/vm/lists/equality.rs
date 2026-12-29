//! Compare the logical sequence, without materializing either flat cache.
use super::{Base, List, Node, Value};
use std::rc::Rc;

// A projected scalar can still have an open representation while its
// surrounding method is lowered. Use the same precision as its column.
pub(super) fn items(a: &Value, b: &Value, domain: Base) -> Option<bool> {
    Some(match (domain, a, b) {
        (Base::Float, x, y) => x.real()? == y.real()?,
        (Base::Rat, Value::Rat(q), Value::Num(n)) | (Base::Rat, Value::Num(n), Value::Rat(q)) => {
            q.0.is_integer() && q.0.numer() == n
        }
        _ => a == b,
    })
}

impl List {
    pub(super) fn equal(&self, other: &Self, domain: Base) -> Option<bool> {
        if self.len() != other.len() {
            return Some(false);
        }
        Some(match domain {
            Base::Int => self.equal_ints(other),
            Base::Float => {
                // In particular identical buffers containing NaN are
                // unequal. Positive and negative zero compare equal.
                if let (Some(Node::Floats(a)), Some(Node::Floats(b))) =
                    (self.0.as_deref(), other.0.as_deref())
                {
                    a[..] == b[..]
                } else {
                    for (a, b) in self.reals().zip(other.reals()) {
                        if a? != b? {
                            return Some(false);
                        }
                    }
                    true
                }
            }
            Base::Rat => self
                .integer_items()
                .zip(other.integer_items())
                .all(|(a, b)| match (a, b) {
                    (Ok(n), Err(Value::Rat(q))) | (Err(Value::Rat(q)), Ok(n)) => {
                        q.0.is_integer() && super::BigInt::from(n) == *q.0.numer()
                    }
                    (Err(Value::Num(n)), Err(Value::Rat(q)))
                    | (Err(Value::Rat(q)), Err(Value::Num(n))) => {
                        q.0.is_integer() && n == q.0.numer()
                    }
                    _ => a == b,
                }),
            Base::Str => {
                for (x, y) in self.texts().zip(other.texts()) {
                    if x? != y? {
                        return Some(false);
                    }
                }
                true
            }
            Base::Bool => self.chunks().flatten().eq(other.chunks().flatten()),
        })
    }

    fn texts(&self) -> impl Iterator<Item = Option<&str>> {
        self.leaves().flat_map(|leaf| {
            let (items, lines) = match leaf {
                Node::Lines(xs) => (&[][..], Some(xs)),
                _ => (leaf.chunk(), None),
            };
            items
                .iter()
                .map(|v| match v {
                    Value::Text(x) => Some(x.as_ref()),
                    _ => None,
                })
                .chain(lines.into_iter().flat_map(|xs| xs.borrowed()).map(Some))
        })
    }

    fn reals(&self) -> impl Iterator<Item = Option<f64>> {
        self.leaves().flat_map(|leaf| {
            let (items, words, floats): (&[Value], &[i64], &[f64]) = match leaf {
                Node::Ints(xs) => (&[], xs, &[]),
                Node::Floats(xs) => (&[], &[], xs),
                _ => (leaf.chunk(), &[], &[]),
            };
            items
                .iter()
                .map(Value::real)
                .chain(words.iter().map(|&n| Some(n as f64)))
                .chain(floats.iter().copied().map(Some))
        })
    }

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
                    | Node::Fields(_)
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
            Node::Fields(xs) => xs.values(),
            Node::Lines(xs) => xs.values(),
            Node::Link { .. } => unreachable!("only leaves are visited"),
        }
    }
}
