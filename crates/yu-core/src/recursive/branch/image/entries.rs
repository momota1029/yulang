//! A private initializer always takes Bool. Keep that entry inline,
//! without reserving four empty call tables in every Body. The portable
//! image still has five positions and loading retains malformed tables
//! for the ordinary verifier to reject.
use super::{Base, Entry, KINDS};
use serde::{Deserialize, Serialize, Serializer};
use std::ops::Index;

type Table = [Option<Entry>; KINDS.len()];

#[derive(Debug, Deserialize)]
#[serde(from = "Table")]
pub(in super::super) enum Entries {
    Boolean(Option<Entry>),
    Full(Box<Table>),
}

impl Entries {
    pub fn only_boolean(&self) -> bool {
        matches!(self, Self::Boolean(Some(_)))
    }

    // For traversals independent of the entry tag, such as call remapping.
    pub fn stored(&self) -> &[Option<Entry>] {
        match self {
            Self::Boolean(entry) => std::slice::from_ref(entry),
            Self::Full(entries) => &entries[..],
        }
    }

    pub fn stored_mut(&mut self) -> &mut [Option<Entry>] {
        match self {
            Self::Boolean(entry) => std::slice::from_mut(entry),
            Self::Full(entries) => &mut entries[..],
        }
    }

    pub fn each_ref(&self) -> [&Option<Entry>; KINDS.len()] {
        std::array::from_fn(|i| &self[i])
    }
}

impl Index<usize> for Entries {
    type Output = Option<Entry>;

    fn index(&self, i: usize) -> &Self::Output {
        match self {
            Self::Boolean(entry) if i == Base::Bool as usize => entry,
            Self::Boolean(_) => &None,
            Self::Full(entries) => &entries[i],
        }
    }
}

impl From<Table> for Entries {
    fn from(table: Table) -> Self {
        match table {
            [None, e, None, None, None] => Self::Boolean(e),
            entries => Self::Full(Box::new(entries)),
        }
    }
}

impl Serialize for Entries {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        self.each_ref().serialize(serializer)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::recursive::branch::Union;

    #[test]
    fn every_pattern_of_missing_entries_round_trips_in_tag_order() {
        for bits in 0..(1 << KINDS.len()) {
            let full = KINDS.map(|a| {
                (bits & (1 << a as usize) != 0).then(|| Entry {
                    returns: Union::atom(a),
                    nominal: None,
                    calls: vec![a as usize],
                })
            });
            let wire = serde_json::to_vec(&full).unwrap();
            let table: Entries = serde_json::from_slice(&wire).unwrap();
            assert_eq!(table.only_boolean(), bits == 1 << Base::Bool as usize);
            assert_eq!(serde_json::to_vec(&table).unwrap(), wire);
        }
        assert!(size_of::<Entries>() < size_of::<Table>());
    }
}
