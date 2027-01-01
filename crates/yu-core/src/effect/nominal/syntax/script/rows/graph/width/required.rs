//! Presence evidence is separate from the shape of a product. A demand
//! for every field can borrow the original layout via its shared handle.
//! Later additions to the layout must not retroactively become demands.
use super::*;
use std::collections::BTreeSet;

#[derive(Clone)]
pub(in super::super) enum Required {
    Layout(product::FieldPorts),
    Keys(Rc<HashSet<Field>>),
}

impl Default for Required {
    fn default() -> Self {
        Self::Layout(product::FieldPorts::default())
    }
}

impl Required {
    pub(super) fn new(fields: &product::FieldPorts, optional: Option<&BTreeSet<Field>>) -> Self {
        match optional {
            Some(keys) if !keys.is_empty() && !fields.is_empty() => Self::Keys(Rc::new(
                fields
                    .keys()
                    .filter(|k| !keys.contains(k))
                    .cloned()
                    .collect(),
            )),
            _ => Self::Layout(fields.clone()),
        }
    }

    // Tuple reads demand every key, even when the shape came from
    // another port. Borrow only the keys of this snapshot. Earlier
    // requirements can extend beyond the currently visible layout.
    pub(super) fn include_layout(&mut self, fields: &product::FieldPorts) {
        if self.is_empty() {
            *self = Self::Layout(fields.clone());
        } else if !self.shares_layout(fields) {
            self.extend(fields.keys().cloned());
        }
    }

    pub(super) fn shares_layout(&self, fields: &product::FieldPorts) -> bool {
        matches!(self, Self::Layout(old) if old.shares_table(fields))
    }

    // Index a wide layout once at its first transfer. Shared recipients
    // may face independently allocated overlapping demands. Keeping a
    // tree there would add a logarithmic lookup per colliding key.
    pub(super) fn index_for_relay(&mut self) -> bool {
        if let Self::Layout(fields) = self
            && fields.len() > 1
        {
            *self = Self::Keys(Rc::new(fields.keys().cloned().collect()));
            return true;
        }
        false
    }

    // Equality of handles is sufficient. Different handles need not
    // disagree on any key; the residual walk handles that case too.
    pub(super) fn shared_with(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Layout(a), Self::Layout(b)) => a.shares_table(b),
            (Self::Keys(a), Self::Keys(b)) => Rc::ptr_eq(a, b),
            _ => false,
        }
    }

    // A single field is transferred as one unit. The recipient may
    // share this snapshot until another field becomes mandatory.
    pub(super) fn singleton(&self) -> bool {
        match self {
            Self::Layout(fields) => fields.len() == 1,
            Self::Keys(keys) => keys.len() == 1,
        }
    }

    pub(super) fn is_empty(&self) -> bool {
        match self {
            Self::Layout(fields) => fields.is_empty(),
            Self::Keys(keys) => keys.is_empty(),
        }
    }

    pub(in super::super) fn contains(&self, key: &Field) -> bool {
        match self {
            Self::Layout(fields) => fields.contains_key(key),
            Self::Keys(keys) => keys.contains(key),
        }
    }

    pub(in super::super) fn iter(&self) -> impl Iterator<Item = &Field> {
        let (layout, keys) = match self {
            Self::Layout(fields) => (Some(fields.keys()), None),
            Self::Keys(keys) => (None, Some(keys.iter())),
        };
        layout
            .into_iter()
            .flatten()
            .chain(keys.into_iter().flatten())
    }

    pub(in super::super) fn insert(&mut self, key: Field) -> bool {
        match self {
            Self::Layout(fields) => {
                if fields.contains_key(&key) {
                    return false;
                }
                let mut keys = HashSet::with_capacity(fields.len() + 1);
                keys.extend(fields.keys().cloned());
                keys.insert(key);
                *self = Self::Keys(Rc::new(keys));
                true
            }
            Self::Keys(keys) => {
                if Rc::strong_count(keys) > 1 && keys.contains(&key) {
                    return false;
                }
                Rc::make_mut(keys).insert(key)
            }
        }
    }

    pub(in super::super) fn extend(&mut self, keys: impl Iterator<Item = Field>) {
        for key in keys {
            self.insert(key);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn key(name: &str) -> Field {
        Field::Name(name.to_owned())
    }

    #[test]
    fn a_demand_keeps_its_original_keys_when_the_layout_or_a_probe_changes() {
        let mut layout = product::FieldPorts::from([(key("x"), 1)]);
        let mut demand = Required::new(&layout, None);
        assert!(!demand.insert(key("x")));
        layout.edit().insert(key("y"), 2);
        assert!(!demand.contains(&key("y")));
        let saved = demand.clone();
        assert!(demand.insert(key("z")));
        assert!(demand.contains(&key("x")));
        assert!(!saved.contains(&key("z")));
        assert!(!layout.contains_key(&key("z")));
    }

    #[test]
    fn optional_fields_are_excluded_until_a_direct_demand_arrives() {
        let layout = product::FieldPorts::from([(key("x"), 1), (key("y"), 2)]);
        let optional = BTreeSet::from([key("y")]);
        let mut demand = Required::new(&layout, Some(&optional));
        let saved = demand.clone();
        assert!(!demand.insert(key("x")));
        assert!(demand.insert(key("y")));
        assert_eq!(saved.iter().cloned().collect::<Vec<_>>(), [key("x")]);
        assert_eq!(demand.iter().count(), 2);
    }

    #[test]
    fn a_complete_tuple_read_keeps_prior_keys_when_the_layout_changes() {
        let mut fields = product::FieldPorts::from([(Field::Index(0), 1), (Field::Index(1), 2)]);
        let mut demand = Required::default();
        demand.include_layout(&fields);
        assert!(demand.shares_layout(&fields));
        let saved = demand.clone();
        fields.edit().remove(&Field::Index(0));
        fields.edit().insert(Field::Index(2), 3);
        assert!(!demand.shares_layout(&fields));
        assert!(!demand.contains(&Field::Index(2)));
        demand.include_layout(&fields);
        assert!((0..3).all(|i| demand.contains(&Field::Index(i))));
        assert!(!saved.contains(&Field::Index(2)));
    }
}
