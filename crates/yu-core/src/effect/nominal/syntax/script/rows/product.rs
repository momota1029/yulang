//! §4.1, §4.3. Nonempty tuples and anonymous records use the same
//! covariant projection rule. Unit remains a scalar bound.
use super::*;
use std::collections::BTreeMap;

mod ports;
pub(super) use ports::FieldPorts;

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub(in super::super) enum Field {
    Index(usize),
    Name(String),
}

pub(super) type Product<T> = BTreeMap<Field, T>;

// The explicit fields of a spread always win. An explicit field
// following the tail has already been turned into an optional lookup.
#[derive(Clone, Debug)]
pub(super) struct Spread<T> {
    pub tail: T,
    pub fixed: std::collections::BTreeSet<Field>,
}

pub(super) fn tuple<T>(fields: &Product<T>) -> bool {
    matches!(fields.keys().next(), Some(Field::Index(_)))
}

// §3.1 permits one direct spread. The first explicit occurrence
// either wins outright or supplies a default for that one base.
enum FieldSource {
    Fixed(Id),
    Default(Id),
}

#[derive(Default)]
pub(super) struct Record {
    fields: Product<FieldSource>,
    base: Option<Id>,
}

impl Record {
    pub fn field(&mut self, key: Field, value: Id) {
        self.fields.entry(key).or_insert(if self.base.is_some() {
            FieldSource::Default(value)
        } else {
            FieldSource::Fixed(value)
        });
    }

    pub fn extend(&mut self, g: &Graph, base: Id) -> Option<()> {
        if g.closed_product(base) {
            let fields = g.products.get(&base)?;
            if tuple(fields) {
                return None;
            }
            for (k, &v) in fields {
                self.field(k.clone(), v);
            }
        } else {
            self.base = Some(base);
        }
        Some(())
    }

    pub fn finish(self, g: &mut Graph, id: Id) -> Option<()> {
        let mut demand = None;
        let mut checks = Product::new();
        let mut items = Product::new();
        for (key, source) in self.fields {
            let value = match source {
                FieldSource::Fixed(value) => value,
                FieldSource::Default(value) => {
                    if checks.len() >= TREE_LIMIT {
                        return None;
                    }
                    let base = self.base?;
                    let record = *demand.get_or_insert_with(|| {
                        let port = g.port();
                        g.flow(base, port);
                        port
                    });
                    let supplied = g.port();
                    checks.insert(key.clone(), supplied);
                    // Every RHS has run. Only the payload and latent rows
                    // depend on presence, unlike a pattern default.
                    g.or_else(record, key.clone(), supplied, value, None)
                }
            };
            items.insert(key, value);
        }
        if let Some(port) = demand {
            g.product(port, checks, false);
        }
        if let Some(base) = self.base {
            g.spread(id, base, items);
        } else {
            g.product(id, items, true);
        }
        Some(())
    }
}

impl Graph {
    pub fn spread(&mut self, id: Id, base: Id, fields: Product<Id>) {
        let tail = self.port();
        self.product(tail, Product::new(), false);
        self.flow(base, tail);
        self.spreads.insert(
            id,
            Spread {
                tail,
                fixed: fields.keys().cloned().collect(),
            },
        );
        self.product(id, fields, true);
    }

    pub fn closed_product(&self, i: Id) -> bool {
        self.provided.contains(&i)
            && !self.spreads.contains_key(&i)
            && !self.optional.contains_key(&i)
    }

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
            Data::Range(_) => return Some(self.literal(Bound::RANGE)),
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
                let id = self.port();
                for key in keys {
                    let field = Field::Name(key.clone());
                    let value = match &items[key] {
                        Data::Optional(pair) => {
                            self.optional.entry(id).or_default().insert(field.clone());
                            &pair.1
                        }
                        value => value,
                    };
                    fields.insert(field, self.constant_inner(value, left, depth + 1)?);
                }
                self.product(id, fields, true);
                return Some(id);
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
        self.products.insert(id, items.into());
    }

    pub fn require_field(&mut self, value: Id, name: String, result: Id) {
        let demand = self.port();
        self.product(demand, [(Field::Name(name), result)].into(), false);
        self.flow(value, demand);
    }
}
