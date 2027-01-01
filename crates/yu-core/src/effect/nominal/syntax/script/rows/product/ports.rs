//! One ordered table per nonempty product, shared by the inference
//! graph, its probes and shape classes. Port numbers are local to the
//! graph. No scalar bounds, effect rows or presence evidence live here.
use super::{Field, Id, Product};
use std::{collections::VecDeque, ops::Deref, rc::Rc};

#[derive(Clone, Default, Debug)]
pub(in super::super) struct FieldPorts(Option<Rc<Product<Id>>>);

impl From<Product<Id>> for FieldPorts {
    fn from(fields: Product<Id>) -> Self {
        Self((!fields.is_empty()).then(|| Rc::new(fields)))
    }
}

impl Deref for FieldPorts {
    type Target = Product<Id>;

    fn deref(&self) -> &Self::Target {
        static EMPTY: Product<Id> = Product::new();
        self.0.as_deref().unwrap_or(&EMPTY)
    }
}

impl<'a> IntoIterator for &'a FieldPorts {
    type Item = (&'a Field, &'a Id);
    type IntoIter = std::collections::btree_map::Iter<'a, Field, Id>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl FieldPorts {
    pub(in super::super) fn shares_table(&self, other: &Self) -> bool {
        match (&self.0, &other.0) {
            (Some(a), Some(b)) => Rc::ptr_eq(a, b),
            (None, None) => true,
            _ => false,
        }
    }

    pub(in super::super) fn edit(&mut self) -> &mut Product<Id> {
        Rc::make_mut(self.0.get_or_insert_with(Rc::default))
    }

    // ShapeProducts.covered and ShapeProducts.disjoint. Empty records
    // need no table. Identical ordered keys already establish agreement
    // on record vs tuple and tuple arity, even for sparse index keys.
    pub(in super::super) fn merge_shape(
        &mut self,
        mut right: Self,
        top: &[bool],
        work: &mut VecDeque<(Id, Id)>,
    ) -> Option<()> {
        if top.is_empty() && self.len() == right.len() && self.keys().eq(right.keys()) {
            work.extend(self.values().copied().zip(right.values().copied()));
            return Some(());
        }
        let tuple = super::tuple(self);
        if tuple != super::tuple(&right) || tuple && self.len() != right.len() {
            return None;
        }
        if self.is_empty() {
            *self = right;
            return Some(());
        }

        // Both traversals visit common keys in the same order. A fixed
        // any on either side suppresses the equation. Otherwise keep
        // the left port, even when the storage comes from the right.
        let mut common = |u: Id, v: Id| {
            if top.get(u) != Some(&true) {
                if top.get(v) == Some(&true) {
                    return v;
                }
                work.push_back((u, v));
            }
            u
        };
        // A wider private table can absorb the smaller map without
        // detaching a shared left table or copying all the right keys.
        if right.len() > self.len()
            && let Some(fields) = right.0.as_mut().and_then(Rc::get_mut)
        {
            for (key, &u) in &*self {
                if let Some(v) = fields.get_mut(key) {
                    *v = common(u, *v);
                } else {
                    fields.insert(key.clone(), u);
                }
            }
            *self = right;
        } else {
            // Keep a shared table intact until the first actual change.
            for (key, &v) in &right {
                if let Some(&u) = self.get(key)
                    && common(u, v) == u
                {
                    continue;
                }
                self.edit().insert(key.clone(), v);
            }
        }
        Some(())
    }
}

#[cfg(test)]
impl<const N: usize> From<[(Field, Id); N]> for FieldPorts {
    fn from(items: [(Field, Id); N]) -> Self {
        Product::from(items).into()
    }
}

#[cfg(test)]
mod tests {
    use super::super::super::Graph;
    use super::*;

    #[test]
    fn record_merges_preserve_any_and_equation_order_with_either_table_shared() {
        // Each key can be absent, ordinary or fixed to any.
        let table = |mut code: usize, base: Id| {
            let mut fields = Product::new();
            for (i, name) in ["a", "ab", "b", "幅"].into_iter().enumerate() {
                if code % 3 != 0 {
                    fields.insert(Field::Name(name.into()), base + 2 * i + code % 3 - 1);
                }
                code /= 3;
            }
            fields
        };
        let top: [_; 16] = std::array::from_fn(|id| id % 2 == 1);
        for a in 0..81 {
            for b in 0..81 {
                let left = table(a, 0);
                let right = table(b, 8);
                let mut expected = left.clone();
                let mut queue = VecDeque::from([(7, 9)]);
                for (key, &v) in &right {
                    match left.get(key) {
                        Some(&u) if top[u] => (),
                        Some(&u) if !top[v] => queue.push_back((u, v)),
                        _ => {
                            expected.insert(key.clone(), v);
                        }
                    }
                }
                for shared in [false, true] {
                    let mut x = FieldPorts::from(left.clone());
                    let y = FieldPorts::from(right.clone());
                    let saved = shared.then(|| (x.clone(), y.clone()));
                    let mut work = VecDeque::from([(7, 9)]);
                    x.merge_shape(y, &top, &mut work).unwrap();
                    assert_eq!(*x, expected);
                    assert_eq!(work, queue);
                    if let Some((l, r)) = saved {
                        assert_eq!(*l, left);
                        assert_eq!(*r, right);
                    }
                }
            }
        }
    }

    #[test]
    fn tuple_arity_and_kind_are_checked_before_moving_fields() {
        let tuple =
            |n| FieldPorts::from((0..n).map(|i| (Field::Index(i), i)).collect::<Product<_>>());
        for (mut left, right) in [
            (tuple(1), tuple(3)),
            (tuple(0), tuple(1)),
            (tuple(2), tuple(0)),
            (tuple(1), [(Field::Name("a".into()), 5)].into()),
        ] {
            let mut work = VecDeque::new();
            assert_eq!(left.merge_shape(right, &[], &mut work), None);
            assert!(work.is_empty());
        }
        let mut work = VecDeque::new();
        let mut left = tuple(24);
        left.merge_shape(tuple(24), &[], &mut work).unwrap();
        assert!(work.into_iter().eq((0..24).map(|i| (i, i))));
    }

    #[test]
    fn spread_in_a_probe_does_not_change_the_open_graph_or_a_peer() {
        let mut original = Graph::default();
        let (base, x, y, result) = (
            original.port(),
            original.port(),
            original.port(),
            original.port(),
        );
        let name = |s: &str| Field::Name(s.into());
        original.product(base, [(name("x"), x), (name("y"), y)].into(), true);
        original.spread(result, base, Product::new());
        let tail = original.spreads[&result].tail;
        let mut probe = original.probe();
        assert!(std::ptr::eq(
            &*probe.products[&base],
            &*original.products[&base]
        ));
        assert_eq!(probe.solve(), Some(true));
        assert!(original.products[&result].is_empty());
        assert!(original.products[&tail].is_empty());
        assert_eq!(probe.products[&result].len(), 2);
        assert!(std::ptr::eq(
            &*probe.products[&result],
            &*probe.products[&tail]
        ));
        probe
            .products
            .get_mut(&tail)
            .unwrap()
            .edit()
            .remove(&name("x"));
        assert!(probe.products[&result].contains_key(&name("x")));
        assert!(!probe.products[&tail].contains_key(&name("x")));
    }
}
