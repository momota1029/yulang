//! Share the immutable Bool entry for every scalar return mask without
//! calls. More general bodies own their entries. The portable image still
//! has five positions, including for malformed input awaiting verification.
use super::{Base, Entry, KINDS, Mask, Union};
use serde::{Deserialize, Serialize, Serializer};
use std::ops::Index;

type Table = [Option<Entry>; KINDS.len()];

#[derive(Debug, Deserialize)]
#[serde(from = "Table")]
pub(in super::super) enum Entries {
    Scalar(&'static Option<Entry>),
    Boolean(Box<Option<Entry>>),
    Full(Box<Table>),
}

impl Entries {
    pub fn scalar(returns: Union) -> Self {
        // Book.tabulate_get. The mask round trip is tested independently
        // of instruction selection, including the empty return mask.
        match SCALARS.get(returns.mask_index()) {
            Some(entry) => Self::Scalar(entry),
            None => Self::Boolean(Box::new(Some(Mask::Scalar(returns).entry(Vec::new())))),
        }
    }

    pub fn boolean(entry: Option<Entry>) -> Self {
        if let Some(Entry {
            returns,
            nominal: None,
            calls,
        }) = &entry
            && calls.is_empty()
        {
            return Self::scalar(*returns);
        }
        Self::Boolean(Box::new(entry))
    }

    pub fn only_boolean(&self) -> bool {
        match self {
            Self::Scalar(_) => true,
            Self::Boolean(entry) => entry.is_some(),
            Self::Full(_) => false,
        }
    }

    // For traversals independent of the entry tag, such as call remapping.
    pub fn stored(&self) -> &[Option<Entry>] {
        match self {
            Self::Scalar(entry) => std::slice::from_ref(*entry),
            Self::Boolean(entry) => std::slice::from_ref(entry),
            Self::Full(entries) => &entries[..],
        }
    }

    // Only call operands can change during pruning. A shared entry
    // never has operands to remap or truncate.
    pub fn call_entries_mut(&mut self) -> &mut [Option<Entry>] {
        match self {
            Self::Scalar(_) => &mut [],
            Self::Boolean(entry) => std::slice::from_mut(entry),
            Self::Full(entries) => &mut entries[..],
        }
    }

    pub fn each_ref(&self) -> [&Option<Entry>; KINDS.len()] {
        std::array::from_fn(|i| &self[i])
    }
}

const MASKS: usize = Union::ALL.mask_index() + 1;

static SCALARS: [Option<Entry>; MASKS] = {
    let mut entries = [const {
        Some(Entry {
            returns: Union::NEVER,
            nominal: None,
            calls: Vec::new(),
        })
    }; MASKS];
    let mut i = 0;
    while i < MASKS {
        entries[i].as_mut().unwrap().returns = Union::from_mask_index(i);
        i += 1;
    }
    entries
};

impl Index<usize> for Entries {
    type Output = Option<Entry>;

    fn index(&self, i: usize) -> &Self::Output {
        match self {
            Self::Scalar(entry) if i == Base::Bool as usize => entry,
            Self::Boolean(entry) if i == Base::Bool as usize => entry,
            Self::Scalar(_) | Self::Boolean(_) => &None,
            Self::Full(entries) => &entries[i],
        }
    }
}

impl From<Table> for Entries {
    fn from(table: Table) -> Self {
        match table {
            [None, e, None, None, None] => Self::boolean(e),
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
    fn private_masks_reuse_only_exact_call_free_scalars() {
        use crate::recursive::branch::Nominal;
        for bits in 0..=u8::MAX {
            // Decode the raw wire number, independently of table construction.
            let returns: Union = serde_json::from_str(&bits.to_string()).unwrap();
            let owned = Mask::Scalar(returns).entry(Vec::new());
            let mut table = Entries::boolean(Some(owned));
            let entry = table[Base::Bool as usize].as_ref().unwrap();
            assert_eq!(entry.returns, returns);
            assert!(entry.nominal.is_none() && entry.calls.is_empty());
            let valid = bits < 1 << KINDS.len();
            assert_eq!(matches!(table, Entries::Scalar(_)), valid);
            if valid {
                let other = Entries::scalar(returns);
                assert!(std::ptr::eq(
                    entry,
                    other[Base::Bool as usize].as_ref().unwrap()
                ));
                assert!(table.call_entries_mut().is_empty());
            }
            let original =
                KINDS.map(|a| (a == Base::Bool).then(|| Mask::Scalar(returns).entry(Vec::new())));
            let wire = serde_json::to_vec(&original).unwrap();
            assert_eq!(serde_json::to_vec(&table).unwrap(), wire);
            let loaded: Entries = serde_json::from_slice(&wire).unwrap();
            assert_eq!(serde_json::to_vec(&loaded).unwrap(), wire);
        }
        let mut called = Entries::boolean(Some(Mask::Scalar(Union::NEVER).entry(vec![9, 4])));
        called.call_entries_mut()[0]
            .as_mut()
            .unwrap()
            .calls
            .swap(0, 1);
        assert_eq!(called.stored()[0].as_ref().unwrap().calls, [4, 9]);
        let named = Nominal {
            owner: 3,
            columns: vec![Union::NEVER],
        };
        let table = Entries::boolean(Some(Mask::Named(named.clone()).entry(Vec::new())));
        assert_eq!(
            table.stored()[0].as_ref().unwrap().nominal.as_ref(),
            Some(&named)
        );
    }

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
