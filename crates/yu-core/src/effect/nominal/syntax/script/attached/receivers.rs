//! §6.2. ReceiverIndex.exact_candidates. No method argument, output
//! or prerequisite participates in this lookup.
use super::*;

#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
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
        if matches!(input, ReceiverKey::Record(_)) {
            let mut candidates = self.candidates(input);
            let first = candidates.next().ok_or(Selection::Missing)?;
            return if candidates.next().is_none() {
                Ok(first)
            } else {
                Err(Selection::Ambiguous)
            };
        }
        match self.by_receiver.get(input) {
            None => Err(Selection::Missing),
            Some(None) => Err(Selection::Ambiguous),
            Some(Some(i)) => Ok(&self.entries[*i]),
        }
    }

    pub(super) fn candidates<'a>(
        &'a self,
        input: &ReceiverKey,
    ) -> impl Iterator<Item = &'a UnaryInstance> {
        self.entries
            .iter()
            .filter(move |d| match (&d.input, input) {
                (ReceiverKey::Record(keys), ReceiverKey::Record(actual)) => {
                    keys.iter().all(|key| actual.binary_search(key).is_ok())
                }
                _ => &d.input == input,
            })
    }
}

// §4.3, §6.2. RecordHead.matches_iff. Each visible field has its own
// variable. Its slot is determined by the key, independently of spelling
// order. No requirement or output here can inspect the remaining row.
pub(super) fn record_head(row: &Node) -> Check<(ReceiverKey, HashMap<String, usize>)> {
    let mut fields = std::collections::BTreeMap::new();
    let mut tail = None;
    for field in row.children() {
        match field.kind() {
            K::NamedRecordTypeClose => break,
            K::RecordTypeSpreadItem => {
                tail = Some(bare_variable(&one(&field, K::TypeExpression)?)?);
                continue;
            }
            K::TypeRecordField if tail.is_none() => (),
            _ => return Err(unsupported(&field)),
        }
        let (key, optional) = product::field_name(&field)?;
        if fields.contains_key(&key) {
            continue;
        }
        if optional {
            return Err(unsupported(&field));
        }
        let var = bare_variable(&one(&field, K::TypeExpression)?)?;
        fields.insert(key, var);
    }
    let tail = tail.ok_or_else(|| unsupported(row))?;
    let mut vars = HashMap::new();
    for (i, name) in fields.values().enumerate() {
        if name == &tail || vars.insert(name.clone(), i).is_some() {
            return Err(unsupported(row));
        }
    }
    Ok((ReceiverKey::Record(fields.into_keys().collect()), vars))
}
