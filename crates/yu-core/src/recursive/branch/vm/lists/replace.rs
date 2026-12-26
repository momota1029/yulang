//! IndexedUpdate.replace_eq. An indexed write must preserve older
//! aliases and the columns captured by a suspended continuation.
use super::{List, Node, Value, integers::word};

impl List {
    // The caller has already checked the index. Halving bounds the stack
    // depth even for a left-associated chain of singleton appends.
    pub(super) fn replace(&self, i: usize, value: &Value) -> Option<Self> {
        let len = self.len();
        if len <= 16 {
            if let Some(Node::Ints(xs)) = self.0.as_deref()
                && let Some(x) = word(value)
            {
                let mut words = xs.to_vec();
                *words.get_mut(i)? = x;
                return Some(Self::ints(words));
            }
            let mut items = self.slice().to_vec();
            *items.get_mut(i)? = value.clone();
            return Some(Self::leaf(items));
        }
        let mid = len / 2;
        let (left, right) = match self.0.as_deref()? {
            Node::Link { left, right, .. } if left.len() == mid => (left.clone(), right.clone()),
            // A leaf can be split into two views without copying its data.
            Node::Leaf(_) | Node::Ints(_) | Node::Floats(_) | Node::Lines(_) | Node::Fields(_) => {
                (self.trim(0, len - mid)?, self.trim(mid, 0)?)
            }
            // Normalize an unbalanced append chain once. Future indexed
            // writes to the result can follow its existing half splits.
            Node::Link { .. } => {
                let xs = self
                    .collect_words()
                    .unwrap_or_else(|| Self::leaf(self.slice().to_vec()));
                return xs.replace(i, value);
            }
            Node::One(_) => unreachable!(),
        };
        if i < mid {
            left.replace(i, value)?.append(&right)
        } else {
            left.append(&right.replace(i - mid, value)?)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::{Rc, Walks};
    use super::*;

    #[test]
    fn successive_writes_share_the_other_half_and_keep_old_values() {
        let num = |i: usize| Value::Num(i.into());
        let original = List::leaf((0..1001).map(num).collect());
        let changed = original.replace(0, &num(99)).unwrap();
        let again = changed.replace(499, &num(77)).unwrap();
        let right = |list: &List| {
            let Some(Node::Link { right, .. }) = list.0.as_deref() else {
                panic!()
            };
            right.0.clone().unwrap()
        };
        assert!(Rc::ptr_eq(&right(&changed), &right(&again)));
        let mut walks = Walks::default();
        for (xs, a, b) in [(&again, 99, 77), (&changed, 99, 499), (&original, 0, 499)] {
            assert_eq!(walks.read(0, xs, 0), Some(num(a)));
            assert_eq!(walks.read(0, xs, 499), Some(num(b)));
            assert_eq!(walks.read(0, xs, 500), Some(num(500)));
        }
    }

    #[test]
    fn writes_after_appends_trimming_and_materialization_match_flat_updates() {
        let mut xs = List::default();
        let mut flat = Vec::new();
        for n in 0..1030 {
            let x = Value::Num(n.into());
            xs = xs.append(&List::one(x.clone())).unwrap();
            flat.push(x);
        }
        xs = xs.trim(9, 4).unwrap();
        flat = flat[9..flat.len() - 4].to_vec();
        for i in [1016, 0, 509, 508, 507, 17, 16, 15, 8, 1016] {
            let before = xs.clone();
            let value = Value::Num((i + 10000).into());
            xs = xs.replace(i, &value).unwrap();
            assert_eq!(before.slice(), flat);
            flat[i] = value;
            assert_eq!(xs.slice(), flat);
        }
    }
}
