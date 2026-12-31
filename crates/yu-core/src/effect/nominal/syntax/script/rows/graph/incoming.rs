//! Deduplicate directed value edges at the first occurrence. A failed
//! alignment must still present the same edges in the same order to
//! the shape diagnostic as the original single-source table.
use super::Id;

// Each slot holds a source or the index of a binary join. A port
// and an extra edge both occupy at least one word, so no index into
// either vector can reach the high bit, including on wasm32.
pub(super) struct Incoming {
    slots: Vec<Id>,
    extra: Vec<Extra>,
    replayed: bool,
    many: rustc_hash::FxHashSet<(Id, Id)>,
}

struct Extra {
    first: Id,
    source: Id,
    target: Id,
}

impl Incoming {
    // The next sparse table validates every candidate index against
    // its inverse, so neither a clear nor a sentinel initialisation
    // is needed when transferring the allocation.
    pub(super) fn into_scratch(self) -> Vec<Id> {
        self.slots
    }

    const JOIN: Id = 1 << (Id::BITS - 1);
    const EMPTY: Id = Id::MAX;

    pub(super) fn new(ports: usize) -> Self {
        Self {
            slots: vec![Self::EMPTY; ports],
            extra: Vec::new(),
            replayed: false,
            many: Default::default(),
        }
    }

    // Most destinations have at most one source. Keep allocation and
    // the secondary membership test out of both alignment loops.
    #[inline(always)]
    pub(super) fn insert(&mut self, s: Id, t: Id) -> bool {
        debug_assert!(s < Self::JOIN);
        if t >= self.slots.len() {
            self.slots.resize(t + 1, Self::EMPTY);
        }
        let slot = &mut self.slots[t];
        if *slot == Self::EMPTY {
            *slot = s;
            true
        } else {
            *slot != s && self.join(s, t)
        }
    }

    #[inline(never)]
    fn join(&mut self, s: Id, t: Id) -> bool {
        if self.replayed {
            return self.many.insert((s, t));
        }
        let slot = &mut self.slots[t];
        let first = if *slot < Self::JOIN {
            let first = *slot;
            *slot = Self::JOIN | self.extra.len();
            first
        } else {
            let pair = &self.extra[*slot - Self::JOIN];
            if s == pair.first {
                return false;
            }
            if s == pair.source || !self.many.insert((s, t)) {
                self.replay();
                return self.many.insert((s, t));
            }
            pair.first
        };
        self.extra.push(Extra {
            first,
            source: s,
            target: t,
        });
        true
    }

    // A duplicate insertion can grow a full table and change diagnostic
    // order. On the first repeated secondary edge, replay all earlier
    // insertions and continue with the original set. The log is therefore
    // bounded by the number of distinct edges even for repeated inputs.
    fn replay(&mut self) {
        self.many = Default::default();
        for edge in std::mem::take(&mut self.extra) {
            self.slots[edge.target] = edge.first;
            self.many.insert((edge.source, edge.target));
        }
        self.replayed = true;
    }

    pub(super) fn edges(mut self) -> impl Iterator<Item = (Id, Id)> {
        if !self.replayed {
            self.replay();
        }
        self.slots
            .into_iter()
            .enumerate()
            .filter_map(|(t, s)| (s != Self::EMPTY).then_some((s, t)))
            .chain(self.many)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashSet;

    #[test]
    fn wide_joins_keep_secondary_sources_until_a_repeat() {
        let mut incoming = Incoming::new(0);
        for target in [3, 65, 4, 201] {
            for source in 0..80 {
                assert!(incoming.insert(source, target));
                assert!(!incoming.insert(0, target));
            }
        }
        assert!(!incoming.insert(37, 65));
        for target in [3, 65, 4, 201] {
            for source in 0..80 {
                assert!(!incoming.insert(source, target));
            }
            assert!(incoming.insert(80, target));
        }
        assert_eq!(incoming.edges().count(), 4 * 81);
    }

    #[test]
    fn binary_and_wide_joins_keep_first_occurrences_and_diagnostic_order() {
        // Replay the original single-slot table on every prefix, including
        // duplicates of a second source at a hash table growth boundary.
        let edges: Vec<_> = (0..128)
            .flat_map(|i| {
                let target = (i * 7) % 19;
                [(i, target), (i, 30), (i, target), (i, 30), (target, 30)]
            })
            .collect();
        for end in 0..=edges.len() {
            let mut seen = Incoming::new(3);
            let mut first = [Id::MAX; 31];
            let mut extra = rustc_hash::FxHashSet::default();
            for &(s, t) in &edges[..end] {
                let fresh = if first[t] == Id::MAX {
                    first[t] = s;
                    true
                } else {
                    first[t] != s && extra.insert((s, t))
                };
                assert_eq!(seen.insert(s, t), fresh);
            }
            let expected = first
                .into_iter()
                .enumerate()
                .filter_map(|(t, s)| (s != Id::MAX).then_some((s, t)))
                .chain(extra);
            assert!(seen.edges().eq(expected), "prefix {end}");
        }
    }

    #[test]
    fn new_destinations_are_deduplicated_too() {
        let mut incoming = Incoming::new(2);
        let edges = [(0, 1), (1, 3), (2, 1), (0, 3)];
        for (s, t) in edges {
            assert!(incoming.insert(s, t));
        }
        for (s, t) in edges {
            assert!(!incoming.insert(s, t));
        }
        assert_eq!(incoming.edges().collect::<HashSet<_>>(), edges.into());
    }
}
