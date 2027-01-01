//! The return arcs have already been composed in the caller (MatchedCalls).
//! A bit denotes an outstanding path query, never an old copy of a cap.
//! Repeated arrivals before a read are met in place, including across calls.
use super::*;

trait Frontier {
    fn insert(&mut self, i: Id);
    fn take(&mut self) -> Option<Id>;
}

impl Frontier for u64 {
    #[inline]
    fn insert(&mut self, i: Id) {
        *self |= 1 << i;
    }

    #[inline]
    fn take(&mut self) -> Option<Id> {
        let i = self.checked_ilog2()? as Id;
        *self ^= 1 << i;
        Some(i)
    }
}

#[derive(Default)]
struct Blocks {
    words: smallvec::SmallVec<[u64; 4]>,
    // Each nonempty word occurs exactly once. Never scan a gap of
    // unrelated ports when a cycle crosses a word boundary.
    active: smallvec::SmallVec<[usize; 4]>,
}

impl Frontier for Blocks {
    fn insert(&mut self, i: Id) {
        let block = i / 64;
        if block >= self.words.len() {
            self.words.resize(block + 1, 0);
        }
        let word = &mut self.words[block];
        if *word == 0 {
            self.active.push(block);
        }
        word.insert(i % 64);
    }

    fn take(&mut self) -> Option<Id> {
        let &block = self.active.last()?;
        let word = &mut self.words[block];
        let bit = word.take().expect("active word");
        if *word == 0 {
            self.active.pop();
        }
        Some(64 * block + bit)
    }
}

impl Graph {
    pub(super) fn path_bounds<const RESUME: bool>(&mut self) -> UpperDelta {
        self.path_bounds_with::<RESUME>(&mut ())
    }

    pub(super) fn path_bounds_with<const RESUME: bool>(
        &mut self,
        writes: &mut impl Writes,
    ) -> UpperDelta {
        if self.ports.len() <= 64 {
            self.discharge::<RESUME>(0u64, writes)
        } else {
            self.discharge::<RESUME>(Blocks::default(), writes)
        }
    }

    fn discharge<const RESUME: bool>(
        &mut self,
        mut pending: impl Frontier,
        writes: &mut impl Writes,
    ) -> UpperDelta {
        #[cfg(test)]
        self.assert_support();
        let mut raw = false;
        for (i, port) in self.capped_ports() {
            if let Some(cap) = port.upper {
                if cap.scalars != cap.scalars.canonical() {
                    raw = true;
                    break;
                }
                if !self.before[i].is_empty() {
                    pending.insert(i);
                }
            }
        }
        // Raw tags require the reference order, even for isolated
        // initial sinks that might receive another cap from a cycle.
        if raw {
            return self.start_upper_with::<RESUME>(|i, old| writes.cap(i, old));
        }
        #[cfg(test)]
        let before = self.ports.iter().map(|p| p.upper).collect();
        while let Some(i) = pending.take() {
            let sent = self.ports[i].upper;
            for &j in &self.before[i] {
                let old = self.ports[j].upper;
                let merged = Port::meet(old, sent);
                if old == merged {
                    continue;
                }
                if old.is_none() {
                    self.bound_support.cap(j);
                }
                writes.cap(j, old);
                self.ports[j].upper = merged;
                if !self.before[j].is_empty() {
                    pending.insert(j);
                }
            }
        }
        #[cfg(test)]
        {
            self.assert_support();
            // Preserve the existing order-sensitive Lean observations
            // on a separate run and compare even on failing inputs.
            upper_probe::compare_resumed(self, before);
        }
        UpperDelta(RESUME.then(Vec::new))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn observe_every_cap_across_words_cycles_and_unreachable_sinks() {
        for offset in [0, 60, 63, 64, 127, 256] {
            let mut g = Graph::default();
            for _ in 0..offset + 1 {
                g.port();
            }
            let right = g.port();
            let disconnected = g.port();
            g.before.push(0, offset);
            g.before.push(offset, right);
            g.before.push(right, 0);
            g.require(right, Bound::scalar(Base::Rat));
            g.require(0, Bound::scalar(Base::Int));
            g.supply(disconnected, Bound::scalar(Base::Str));
            g.require(disconnected, Bound::scalar(Base::Int));
            assert!(g.path_bounds::<true>().0.is_some());
            for i in [0, offset, right] {
                assert_eq!(g.ports[i].upper, Some(Bound::scalar(Base::Int)));
            }
            assert_eq!(g.check_bounds(), Some(false));
        }
    }

    #[test]
    fn agrees_with_ordered_propagation_on_all_three_point_relations() {
        for edges in 0..512 {
            for offset in [0, 63] {
                let mut g = Graph::default();
                for _ in 0..offset + 3 {
                    g.port();
                }
                for i in 0..3 {
                    for j in 0..3 {
                        if edges & (1 << (3 * i + j)) != 0 {
                            g.before.push(offset + i, offset + j);
                        }
                    }
                }
                g.require(offset, Bound::scalar(Base::Bool));
                g.require(offset + 2, Bound::scalar(Base::Rat));
                assert!(g.path_bounds::<true>().0.is_some());
            }
        }
    }
}
