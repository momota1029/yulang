//! Bounded hash-consing for immutable list construction. The node itself
//! contains the entire key. Retaining a join also retains its two operands,
//! so their addresses cannot be recycled. See ScriptBatches.cons_exact.
use super::{List, Node, Rc, Value};
use std::hash::{BuildHasher, RandomState};

const BUCKETS: usize = 512;
const MAX_ITEMS: usize = 8;

#[derive(Default)]
pub(crate) struct Memo {
    hash: RandomState,
    entries: Vec<List>,
    #[cfg(test)]
    pub(crate) hits: usize,
}

impl Memo {
    pub(super) fn one(&mut self, x: &Value) -> List {
        let hash = match x {
            Value::Bit(b) => usize::from(*b) + 257,
            Value::Num(n) => match i64::try_from(n) {
                Ok(i) => i as usize,
                Err(_) => return List::one(x.clone()),
            },
            Value::Text(t) if t.len() <= 64 => self.hash.hash_one(t) as usize,
            _ => return List::one(x.clone()),
        };
        let entry = self.bucket(hash);
        if matches!(entry.0.as_deref(), Some(Node::One(old)) if old == x) {
            let found = entry.clone();
            #[cfg(test)]
            {
                self.hits += 1;
            }
            return found;
        }
        *entry = List::one(x.clone());
        entry.clone()
    }

    pub(super) fn append(&mut self, xs: &List, ys: &List) -> Option<List> {
        let (Some(a), Some(b)) = (&xs.0, &ys.0) else {
            return xs.append(ys);
        };
        if xs.len().saturating_add(ys.len()) > MAX_ITEMS {
            return xs.append(ys);
        }
        let x = Rc::as_ptr(a).addr() >> 4;
        let y = Rc::as_ptr(b).addr() >> 4;
        let entry = self.bucket(x.wrapping_mul(31) ^ y);
        if let Some(Node::Link { left, right, .. }) = entry.0.as_deref()
            && left.0.as_ref().is_some_and(|l| Rc::ptr_eq(l, a))
            && right.0.as_ref().is_some_and(|r| Rc::ptr_eq(r, b))
        {
            let found = entry.clone();
            #[cfg(test)]
            {
                self.hits += 1;
            }
            return Some(found);
        }
        let result = xs.append(ys)?;
        if small(a) && small(b) {
            *entry = result.clone();
        }
        Some(result)
    }

    fn bucket(&mut self, hash: usize) -> &mut List {
        if self.entries.is_empty() {
            self.entries.resize_with(BUCKETS, List::default);
        }
        let i = hash % self.entries.len();
        &mut self.entries[i]
    }
}

// Called only after the total length check. Each branch has two nonempty
// children. A short chunk view could pin an arbitrarily large backing array.
fn small(node: &Node) -> bool {
    match node {
        Node::One(Value::Bit(_)) => true,
        Node::One(Value::Num(n)) => n.bits() <= 64,
        Node::One(Value::Text(t)) => t.len() <= 64,
        Node::Link { left, right, .. } => {
            left.0.as_deref().is_some_and(small) && right.0.as_deref().is_some_and(small)
        }
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn shared(a: &List, b: &List) -> bool {
        Rc::ptr_eq(a.0.as_ref().unwrap(), b.0.as_ref().unwrap())
    }

    #[test]
    fn collisions_check_kind_value_and_both_children_in_order() {
        let mut memo = Memo {
            entries: vec![List::default()],
            ..Default::default()
        };
        let values = [
            Value::Bit(true),
            Value::Num(1.into()),
            Value::Num((-1).into()),
            Value::Text("前".into()),
            Value::Text("後".into()),
        ];
        let [a, b, c, d, e] = values.each_ref().map(|x| {
            let one = memo.one(x);
            assert_eq!(one.slice(), std::slice::from_ref(x));
            assert!(shared(&one, &memo.one(x)));
            one
        });
        for (left, right) in [(&a, &b), (&c, &b), (&c, &d), (&d, &c), (&d, &e)] {
            let joined = memo.append(left, right).unwrap();
            assert_eq!(joined.slice(), left.append(right).unwrap().slice());
            assert!(shared(&joined, &memo.append(left, right).unwrap()));
        }
        // The result must survive eviction of either descendant.
        let head = memo.one(&values[1]);
        let tail = memo.one(&values[2]);
        let pair = memo.append(&head, &tail).unwrap();
        let triple = memo.append(&a, &pair).unwrap();
        assert!(shared(&triple, &memo.append(&a, &pair).unwrap()));
        assert_eq!(triple.slice(), &values[..3]);
        assert_eq!(memo.one(&values[0]).slice(), &values[..1]);
    }

    #[test]
    fn storage_excludes_large_payloads_and_views_and_stops_at_the_length_limit() {
        let mut memo = Memo::default();
        let head = memo.one(&Value::Bit(false));
        let mut xs = head.clone();
        for _ in 1..MAX_ITEMS {
            xs = memo.append(&head, &xs).unwrap();
        }
        assert!(
            memo.entries
                .iter()
                .any(|entry| entry.0.is_some() && shared(entry, &xs))
        );
        let big = memo.append(&head, &xs).unwrap();
        assert_eq!(Rc::strong_count(big.0.as_ref().unwrap()), 1);
        let view = List::leaf(vec![Value::Bit(true); 4096])
            .trim(4095, 0)
            .unwrap();
        for part in [
            view,
            memo.one(&Value::Text("x".repeat(65).into())),
            memo.one(&Value::Num(num_bigint::BigInt::from(1) << 128usize)),
        ] {
            assert_eq!(Rc::strong_count(part.0.as_ref().unwrap()), 1);
            let pair = memo.append(&part, &head).unwrap();
            assert_eq!(Rc::strong_count(pair.0.as_ref().unwrap()), 1);
        }
        assert_eq!(memo.entries.len(), BUCKETS);
    }
}
