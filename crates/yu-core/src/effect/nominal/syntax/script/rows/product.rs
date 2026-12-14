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
    // A closed data binding can determine presence at a later call.
    // Do not give weak closures or untyped runtime cells fresh schemes.
    pub fn constant(&mut self, value: &Data) -> Option<Id> {
        let mut left = TREE_LIMIT;
        self.constant_inner(value, &mut left, 0)
    }

    fn constant_inner(&mut self, value: &Data, left: &mut usize, depth: usize) -> Option<Id> {
        *left = left.checked_sub(1)?;
        if depth > 128 {
            return None;
        }
        let mut fields = Product::new();
        match value {
            Data::Scalar(b, _) => return Some(self.literal(Bound::scalar(*b))),
            Data::Tuple(items) if items.is_empty() => return Some(self.literal(Bound::UNIT)),
            Data::Tuple(items) => {
                for (index, v) in items.iter().enumerate() {
                    fields.insert(
                        Field::Index(index),
                        self.constant_inner(v, left, depth + 1)?,
                    );
                }
            }
            Data::Record(None, items) => {
                let mut keys: Vec<_> = items.keys().collect();
                keys.sort_unstable();
                for key in keys {
                    fields.insert(
                        Field::Name(key.clone()),
                        self.constant_inner(&items[key], left, depth + 1)?,
                    );
                }
            }
            _ => return None,
        }
        let id = self.port();
        self.product(id, fields, true);
        Some(id)
    }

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
