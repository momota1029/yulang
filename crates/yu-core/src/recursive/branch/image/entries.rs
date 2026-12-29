//! Share the immutable Bool entry for every scalar return mask without
//! calls. More general bodies own their entries. The portable image still
//! has five positions, including for malformed input awaiting verification.
use super::{Base, Entry, KINDS, Mask, STRIDE, Union};
use serde::{Deserialize, Serialize, Serializer};
use std::{ops::Index, sync::Arc};

type Table = [Option<Entry>; KINDS.len()];

#[derive(Debug, Deserialize)]
#[serde(from = "Table")]
pub(in super::super) enum Entries {
    Scalar(&'static Option<Entry>),
    Boolean(Arc<Option<Entry>>),
    Full(Box<Table>),
}

impl Entries {
    pub fn scalar(returns: Union) -> Self {
        // Book.tabulate_get. The mask round trip is tested independently
        // of instruction selection, including the empty return mask.
        match SCALARS.get(returns.mask_index()) {
            Some(entry) => Self::Scalar(entry),
            None => Self::Boolean(Arc::new(Some(Mask::Scalar(returns).entry(Vec::new())))),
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
        Self::Boolean(Arc::new(entry))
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

    // Logical indices of the stored positions, in the original order.
    // A one-position table represents Bool even when its entry is absent.
    pub fn indexed(&self) -> impl Iterator<Item = (usize, &Entry)> {
        let slots = self.stored();
        let first = if slots.len() == 1 {
            Base::Bool as usize
        } else {
            0
        };
        slots
            .iter()
            .enumerate()
            .filter_map(move |(i, e)| Some((first + i, e.as_ref()?)))
    }

    // Pruning remaps or truncates call operands. A static scalar has
    // none. Separate shared operands before touching the other tables.
    pub fn call_entries_mut(&mut self) -> &mut [Option<Entry>] {
        match self {
            Self::Scalar(_) => &mut [],
            Self::Boolean(entry) => std::slice::from_mut(Arc::make_mut(entry)),
            Self::Full(entries) => &mut entries[..],
        }
    }

    pub fn each_ref(&self) -> [&Option<Entry>; KINDS.len()] {
        std::array::from_fn(|i| &self[i])
    }
}

// Keep the candidate pointers within 64 bytes on 64-bit hosts, even
// for a script that reaches many different functions.
const BUCKETS: usize = 8;

/// Per link. The first callee selects a candidate, never a result.
/// Specialization still computes the exact return mask and all operands.
#[derive(Default)]
pub(in super::super) struct RecentCalls {
    last: [Option<Arc<Option<Entry>>>; BUCKETS],
    scratch: Vec<usize>,
}

impl RecentCalls {
    pub fn operands(&mut self, count: usize) -> Vec<usize> {
        // Do not leave a large buffer attached to a smaller body.
        if count != 0 && self.scratch.capacity() == count {
            std::mem::take(&mut self.scratch)
        } else {
            Vec::with_capacity(count)
        }
    }

    pub fn intern(&mut self, entry: Option<Entry>) -> Entries {
        let Some(entry) = entry else {
            return Entries::boolean(None);
        };
        if entry.calls.is_empty() || entry.nominal.is_some() {
            return Entries::boolean(Some(entry));
        }
        // PrimitiveMemo.lookup_exact with the identity function.
        let slot = &mut self.last[(entry.calls[0] / STRIDE) % BUCKETS];
        if let Some(last) = slot
            && last.as_ref().as_ref() == Some(&entry)
        {
            self.scratch = entry.calls;
            self.scratch.clear();
            return Entries::Boolean(last.clone());
        }
        let shared = Arc::new(Some(entry));
        *slot = Some(shared.clone());
        Entries::Boolean(shared)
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
    fn alternating_targets_reuse_entries_and_collisions_only_replace_them() {
        let mut pool = RecentCalls::default();
        let call = |i| Some(Mask::Scalar(Union::ALL).entry(vec![STRIDE * i, 7]));
        let a = pool.intern(call(0));
        let b = pool.intern(call(1));
        let again = pool.intern(call(0));
        assert!(std::ptr::eq(&a.stored()[0], &again.stored()[0]));
        let collision = pool.intern(call(BUCKETS));
        assert_eq!(
            collision.stored()[0].as_ref().unwrap().calls,
            [STRIDE * BUCKETS, 7]
        );
        assert_eq!(a.stored()[0].as_ref().unwrap().calls, [0, 7]);
        let again = pool.intern(call(1));
        assert!(std::ptr::eq(&b.stored()[0], &again.stored()[0]));
    }

    #[test]
    fn reuse_compares_result_and_call_order_and_detaches_before_remapping() {
        let mut pool = RecentCalls::default();
        let entry = |mask, a, b| Some(Mask::Scalar(mask).entry(vec![a, b]));
        let first = pool.intern(entry(Union::ALL, 9, 4));
        let mut second = pool.intern(entry(Union::ALL, 9, 4));
        assert!(std::ptr::eq(&first.stored()[0], &second.stored()[0]));
        let buffer = pool.operands(2);
        assert!(buffer.is_empty() && buffer.capacity() >= 2);
        assert!(pool.operands(0).is_empty());
        second.call_entries_mut()[0]
            .as_mut()
            .unwrap()
            .calls
            .truncate(1);
        assert_eq!(first.stored()[0].as_ref().unwrap().calls, [9, 4]);
        let reordered = pool.intern(entry(Union::ALL, 4, 9));
        let other = pool.intern(entry(Union::NEVER, 4, 9));
        assert_eq!(reordered.stored()[0].as_ref().unwrap().calls, [4, 9]);
        assert_eq!(other.stored()[0].as_ref().unwrap().returns, Union::NEVER);
    }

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
            assert!(
                table.indexed().eq(full
                    .iter()
                    .enumerate()
                    .filter_map(|(i, entry)| Some((i, entry.as_ref()?))))
            );
            assert_eq!(serde_json::to_vec(&table).unwrap(), wire);
        }
        assert!(size_of::<Entries>() < size_of::<Table>());
    }
}
