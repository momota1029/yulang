//! §4.4 and §6. Inference can ask whether *any* nominal receiver has
//! a visible method before the receiver type is known. Key by spelling
//! first so these queries use the same declarations as an exact lookup.
use super::{Definition, HashMap, Rc};

#[derive(Default, Clone)]
pub(in super::super) struct Methods {
    names: HashMap<String, HashMap<String, Rc<Definition>>>,
}

impl Methods {
    pub(super) fn insert(&mut self, owner: &str, key: &str, f: Rc<Definition>) -> bool {
        use std::collections::hash_map::Entry;
        let methods = self.names.entry(key.into()).or_default();
        let Entry::Vacant(slot) = methods.entry(owner.into()) else {
            return false;
        };
        slot.insert(f);
        true
    }

    pub(in super::super) fn named(
        &self,
        name: &str,
    ) -> impl Iterator<Item = (&String, &Rc<Definition>)> {
        self.names.get(name).into_iter().flatten()
    }

    pub(in super::super) fn get(&self, owner: &str, name: &str) -> Option<&Rc<Definition>> {
        self.names.get(name)?.get(owner)
    }

    pub(in super::super) fn iter(
        &self,
    ) -> impl Iterator<Item = ((&String, &String), &Rc<Definition>)> {
        self.names
            .iter()
            .flat_map(|(name, owners)| owners.iter().map(move |(owner, f)| ((owner, name), f)))
    }

    pub(in super::super) fn values(&self) -> impl Iterator<Item = &Rc<Definition>> {
        self.names.values().flat_map(HashMap::values)
    }
}
