//! ShortIndex. An arrow and a list may coexist even in a conflicting
//! graph. Only the escape code reads an exception for the given owner.
//! A short overwrite or truncation makes a previous exception invisible.
use super::{Id, PortMap};
use std::num::NonZeroU32;

pub(super) type Slot = Option<NonZeroU32>;

#[derive(Clone, Default)]
pub(super) struct Wide(Option<Box<PortMap<Id>>>);

impl Wide {
    #[inline]
    pub(super) fn store(&mut self, owner: Id, index: Id) -> Slot {
        if index < u32::MAX as Id - 1 {
            NonZeroU32::new(index as u32 + 1)
        } else {
            self.save(owner, index);
            Some(NonZeroU32::MAX)
        }
    }

    #[cold]
    fn save(&mut self, owner: Id, index: Id) {
        self.0.get_or_insert_default().insert(owner, index);
    }

    #[inline]
    pub(super) fn read(&self, owner: Id, slot: Slot) -> Option<Id> {
        let code = slot?.get();
        Some(if code == u32::MAX {
            self.saved(owner)
        } else {
            (code - 1) as Id
        })
    }

    #[cold]
    fn saved(&self, owner: Id) -> Id {
        self.0.as_ref().expect("escaped index")[&owner]
    }
}

#[test]
fn only_an_escape_reads_the_full_index() {
    let mut wide = Wide::default();
    let edge = u32::MAX as Id - 1;
    let short = wide.store(3, edge - 1);
    assert!(wide.0.is_none());
    let other = wide.store(8, Id::MAX);
    for value in [edge, edge + 1, Id::MAX, 1, 0] {
        let slot = wide.store(3, value);
        assert_eq!(wide.read(3, slot), Some(value));
        assert_eq!(wide.read(8, other), Some(Id::MAX));
        assert_eq!(wide.read(3, short), Some(edge - 1));
        assert_eq!(wide.read(3, None), None);
    }
}
