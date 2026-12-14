//! §4.1, §4.3. Nonempty tuples and anonymous records use the same
//! covariant projection rule. Unit remains a scalar bound.
use super::*;
use std::collections::BTreeMap;

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub(super) enum Field {
    Index(usize),
    Name(String),
}

pub(super) type Product<T> = BTreeMap<Field, T>;

pub(super) fn tuple<T>(fields: &Product<T>) -> bool {
    matches!(fields.keys().next(), Some(Field::Index(_)))
}

impl Graph {
    pub fn product(&mut self, id: Id, items: Product<Id>, provided: bool) {
        if provided {
            self.provided.insert(id);
        }
        self.products.insert(id, items);
    }

    pub fn require_field(&mut self, value: Id, name: String, result: Id) {
        let demand = self.port();
        self.product(demand, [(Field::Name(name), result)].into(), false);
        self.flow(value, demand);
    }
}
