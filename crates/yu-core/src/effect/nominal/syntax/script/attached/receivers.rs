//! §6.2. ReceiverIndex.exact_candidates. No method argument, output
//! or prerequisite participates in this lookup.
use super::*;

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(in super::super) struct UnaryTable {
    entries: Vec<UnaryInstance>,
    // Missing, ambiguous and unique remain distinct. Retain the original
    // entries in source order for the diagnostic on an ambiguous use.
    by_receiver: HashMap<ReceiverKey, Option<usize>>,
}

impl std::hash::Hash for UnaryTable {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.entries.hash(state);
    }
}

impl Catalog {
    // A where clause may already refer to the signature. Publish once
    // after collecting all impls, before refreshing those references in
    // infer_impl_premises. Never clone a growing table on each insert.
    pub(in super::super) fn index_receivers(&mut self) {
        for role in self.roles.values_mut().filter(|r| !r.instances.is_empty()) {
            let entries = std::mem::take(&mut role.instances);
            let mut by_receiver = HashMap::with_capacity(entries.len());
            for (index, instance) in entries.iter().enumerate() {
                by_receiver
                    .entry(instance.input.clone())
                    .and_modify(|slot| *slot = None)
                    .or_insert(Some(index));
            }
            Arc::make_mut(&mut role.signature).unary = Some(UnaryTable {
                entries,
                by_receiver,
            });
        }
    }
}

impl UnaryTable {
    pub(super) fn select(&self, input: &ReceiverKey) -> Result<&UnaryInstance, Selection> {
        match self.by_receiver.get(input) {
            None => Err(Selection::Missing),
            Some(None) => Err(Selection::Ambiguous),
            Some(Some(i)) => Ok(&self.entries[*i]),
        }
    }

    pub(super) fn candidates<'a>(
        &'a self,
        input: &'a ReceiverKey,
    ) -> impl Iterator<Item = &'a UnaryInstance> {
        self.entries.iter().filter(move |d| &d.input == input)
    }
}
