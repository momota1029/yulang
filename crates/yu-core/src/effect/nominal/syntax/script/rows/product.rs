//! §4.1, §4.3. Nonempty tuples and anonymous records use the same
//! covariant projection rule. Unit remains a scalar bound.
use super::*;
use std::collections::BTreeMap;

mod ports;
pub(super) use ports::FieldPorts;

#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub(in super::super) enum Field {
    Index(usize),
    Name(String),
}

/// A tree's checked parameters and a column item use the same finite
/// value shapes. An unconstrained leaf keeps its scalar/sequence choice
/// deferred to layout inference.
pub(in super::super) use crate::recursive::branch::lists::RowShape as TreeArgument;

pub(in super::super) enum TreePort<'a> {
    Input(&'a Definition, &'a str),
    Result(&'a Definition),
    Applied(TreeFamily, Vec<TreeArgument>),
}

impl TreePort<'_> {
    // Empty constructors have no payload to inspect. Use the checked
    // function port, including when the constructor occurs in a result.
    pub(in super::super) fn arguments(
        self,
        owner: TreeFamily,
        budget: &mut usize,
        depth: usize,
    ) -> Option<Vec<TreeArgument>> {
        let (f, name) = match self {
            Self::Input(f, name) => (f, Some(name)),
            Self::Result(f) => (f, None),
            Self::Applied(family, args) => return (owner == family).then_some(args),
        };
        let mut ty = &f.inferred.get()?.ty;
        let mut input_ty = None;
        for param in &f.params {
            let Ty::Arrow(input, _, result) = ty else {
                return None;
            };
            if let Some(name) = name
                && let bindings::Param::Pattern {
                    node, effective, ..
                } = param
                && let Some(binding) = effective.open(node)
                && binding.head.kind() == K::IdentifierPattern
                && identifier(&binding.head).as_deref() == Ok(name)
            {
                input_ty = Some(input.as_ref());
                break;
            }
            ty = result;
        }
        let ty = if name.is_some() { input_ty? } else { ty };
        let Ty::Enum(head, payload) = ty else {
            return None;
        };
        let unary = match head.owner {
            Nominal::Enum(id) if owner == TreeFamily::Enum(id) => true,
            Nominal::MultiEnum(id) if owner == TreeFamily::Enum(id) => false,
            Nominal::Struct { id, unary } if owner == TreeFamily::Struct(id) => unary,
            _ => return None,
        };
        fn read(ty: &Ty, left: &mut usize, depth: usize) -> Option<TreeArgument> {
            if depth == 0 || *left == 0 {
                return None;
            }
            *left -= 1;
            if let Ty::List(_, item, _, _) = ty {
                return Some(TreeArgument::List(Rc::new(read(item, left, depth - 1)?)));
            }
            if matches!(ty, Ty::Arrow(..)) {
                return None;
            }
            let Ty::Product(xs, layout) = ty else {
                return Some(TreeArgument::Leaf);
            };
            if !layout.optional.is_empty() || layout.open || layout.spread.is_some() {
                return None;
            }
            if tuple(xs) {
                let fields = (0..xs.len())
                    .map(|i| read(xs.get(&Field::Index(i))?, left, depth - 1))
                    .collect::<Option<_>>()?;
                Some(TreeArgument::Tuple(fields))
            } else {
                let fields = xs
                    .iter()
                    .map(|(k, x)| {
                        let Field::Name(label) = k else { return None };
                        Some((label.clone(), read(x, left, depth - 1)?))
                    })
                    .collect::<Option<_>>()?;
                Some(TreeArgument::Record(None, fields))
            }
        }
        if unary {
            return Some(vec![read(payload, budget, depth)?]);
        }
        let Ty::Product(xs, _) = payload.as_ref() else {
            return None;
        };
        (0..xs.len())
            .map(|i| read(xs.get(&Field::Index(i))?, budget, depth))
            .collect()
    }
}

pub(super) type Product<T> = BTreeMap<Field, T>;

// The explicit fields of a spread always win. An explicit field
// following the tail has already been turned into an optional lookup.
#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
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
#[derive(Default)]
pub(super) struct Record {
    // A closed record hands its already sorted fields directly to Graph.
    // A still-open spread is the only case that needs a separate default map.
    fixed: Product<Id>,
    defaults: Product<Id>,
    base: Option<Id>,
}

impl Record {
    pub fn field(&mut self, key: Field, value: Id) {
        if self.base.is_none() {
            self.fixed.entry(key).or_insert(value);
        } else if !self.fixed.contains_key(&key) {
            self.defaults.entry(key).or_insert(value);
        }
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
        let Some(base) = self.base else {
            debug_assert!(self.defaults.is_empty());
            g.product(id, self.fixed, true);
            return Some(());
        };
        let mut demand = None;
        let mut checks = Product::new();
        let mut items = self.fixed;
        for (key, value) in self.defaults {
            if checks.len() >= TREE_LIMIT {
                return None;
            }
            let record = *demand.get_or_insert_with(|| {
                let port = g.port();
                g.flow(base, port);
                port
            });
            let supplied = g.port();
            checks.insert(key.clone(), supplied);
            // Every RHS has run. Only the payload and latent rows
            // depend on presence, unlike a pattern default.
            let value = g.or_else(record, key.clone(), supplied, value, None);
            items.insert(key, value);
        }
        if let Some(port) = demand {
            g.product(port, checks, false);
        }
        g.spread(id, base, items);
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
        self.field_demand(value, name, result, None);
    }

    pub fn field_demand(
        &mut self,
        value: Id,
        name: String,
        result: Id,
        site: Option<text::FieldScope>,
    ) {
        let demand = self.port();
        let key = Field::Name(name);
        if let Some(site) = site {
            self.field_reads
                .insert(demand, Arc::new([(key.clone(), site)].into()));
        }
        self.product(demand, [(key, result)].into(), false);
        self.flow(value, demand);
    }
}
