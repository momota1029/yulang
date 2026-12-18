//! One ordered table per nonempty product, shared by the inference
//! graph, its probes and shape classes. Port numbers are local to the
//! graph. No scalar bounds, effect rows or presence evidence live here.
use super::{Field, Id, Product};
use std::{ops::Deref, rc::Rc};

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
    pub(in super::super) fn edit(&mut self) -> &mut Product<Id> {
        Rc::make_mut(self.0.get_or_insert_with(Rc::default))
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
