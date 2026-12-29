//! Thread-local observations for the edit probe. Never enabled for timing.
use super::*;
use std::{cell::RefCell, collections::HashSet};

#[derive(Default)]
pub struct Stats {
    pub roots: usize,
    pub widest: usize,
    pub builds: usize,
    pub built_rows: usize,
    // Keep the allocation identities distinct even if the old document
    // is dropped during the edit. Don't keep its trees or indexes alive.
    owners: Vec<Weak<GreenNodeData>>,
}

impl Stats {
    /// Count slots whose table was populated when the earlier phase ended.
    pub fn shared_with(&self, old: &Stats) -> usize {
        let ready: HashSet<_> = old.owners.iter().map(Weak::as_ptr).collect();
        self.owners
            .iter()
            .filter(|w| ready.contains(&w.as_ptr()))
            .count()
    }
}

thread_local! {
    static ACTIVE: RefCell<Option<Stats>> = const { RefCell::new(None) };
}

pub fn begin() {
    assert!(ACTIVE.replace(Some(Stats::default())).is_none());
}

pub fn finish() -> Stats {
    let mut stats = ACTIVE.take().unwrap();
    stats
        .owners
        .retain(|w| w.upgrade().is_some_and(|n| n.descendants.get().is_some()));
    stats
}

// Observe the widest root to exclude small reparsed windows and the prelude.
pub(crate) fn open(root: &GreenNodeData) {
    ACTIVE.with_borrow_mut(|active| {
        let Some(stats) = active else { return };
        stats.roots += 1;
        let children = root.slots().iter().filter_map(|s| s.element.as_node());
        let width = children.clone().count();
        if width > stats.widest {
            stats.widest = width;
            stats.owners = children.map(|n| n.owner.clone()).collect();
        }
    });
}

pub(crate) fn build(rows: u32) {
    ACTIVE.with_borrow_mut(|active| {
        if let Some(stats) = active {
            stats.builds += 1;
            stats.built_rows += rows as usize;
        }
    });
}
