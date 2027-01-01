//! SparseInputs.trace. The structure pass adds the first value edges.
//! Before then, every port (including a newly allocated one) reads [].
//! Copying an unexpanded graph does not initialise any supplier rows.
use super::{Id, Port, Predecessors, ports::Ports};
use std::ops::Index;

mod effects;
pub(super) use effects::Rows;

// A port and a join each occupy more than one byte. Both indices
// therefore lie below HIGH - 1, including on wasm32.
const HIGH: Id = 1 << (Id::BITS - 1);
const EMPTY: Id = Id::MAX;

#[derive(Clone, Default)]
pub(super) struct Inputs {
    slots: Ports<Id>,
    joins: Ports<Predecessors>,
}

impl Index<Id> for Inputs {
    type Output = [Id];

    #[inline]
    fn index(&self, i: Id) -> &[Id] {
        let Some(slot) = self.slots.get(i) else {
            return &[];
        };
        if *slot < HIGH {
            std::slice::from_ref(slot)
        } else if *slot == EMPTY {
            &[]
        } else {
            &self.joins[*slot - HIGH]
        }
    }
}

impl Inputs {
    // All omitted suffix slots are empty. Only edge consumers may
    // skip them. A consumer of isolated vertices uses the port count.
    pub(super) fn edges(&self) -> impl Iterator<Item = (Id, Id)> + '_ {
        (0..self.slots.len()).flat_map(|to| self[to].iter().map(move |&from| (from, to)))
    }

    pub(super) fn is_empty(&self) -> bool {
        self.slots.is_empty()
    }

    pub(super) fn enable_reuse(&mut self) {
        self.slots.enable_reuse();
        if !self.joins.is_empty() {
            self.joins.enable_reuse();
        }
    }

    pub(super) fn reset(&mut self) {
        self.slots.clear();
        self.joins.clear();
    }

    pub(super) fn prepare(&mut self, n: usize) {
        if self.slots.len() < n {
            self.slots.resize(n, EMPTY);
        }
    }

    #[inline]
    pub(super) fn push(&mut self, dst: Id, src: Id) {
        const { assert!(size_of::<Port>() > 1 && size_of::<Predecessors>() > 1) }
        debug_assert!(src < HIGH && dst < HIGH);
        self.prepare(dst + 1);
        let slot = self.slots[dst];
        if slot == EMPTY {
            self.slots[dst] = src;
        } else if slot < HIGH {
            let j = self.joins.len();
            self.joins.push(Predecessors::from_buf([slot, src]));
            self.slots[dst] = HIGH + j;
        } else {
            self.joins[slot - HIGH].push(src);
        }
    }

    // A promoted slot stays private even if a rollback leaves it
    // with less than two edges. Future appends reuse that row.
    pub(super) fn truncate(&mut self, dst: Id, n: usize) {
        // Rollback checks every row. No edit is needed for unchanged
        // lengths, and truncating a join does not change its index.
        if self[dst].len() <= n {
            return;
        }
        let slot = self.slots[dst];
        if slot < HIGH {
            self.slots[dst] = EMPTY;
        } else {
            self.joins[slot - HIGH].truncate(n);
        }
    }

    // Only the projection of a multi-declaration SCC requires mutable
    // rows for every port. Move the spilled allocations in both directions.
    pub(super) fn take_rows(&mut self, n: usize) -> Vec<Predecessors> {
        self.prepare(n);
        debug_assert_eq!(self.slots.len(), n);
        let rows = self
            .slots
            .iter()
            .map(|&v| {
                if v < HIGH {
                    smallvec::smallvec![v]
                } else if v == EMPTY {
                    Predecessors::new()
                } else {
                    std::mem::take(&mut self.joins[v - HIGH])
                }
            })
            .collect();
        self.reset();
        rows
    }

    pub(super) fn install(&mut self, rows: Vec<Predecessors>) {
        self.reset();
        self.slots
            .extend(rows.into_iter().map(|row| match row.as_slice() {
                [] => EMPTY,
                &[i] => i,
                _ => {
                    let j = self.joins.len();
                    self.joins.push(row);
                    HIGH + j
                }
            }));
    }

    #[cfg(test)]
    pub(super) fn extend(&mut self, dst: Id, row: impl IntoIterator<Item = Id>) {
        for src in row {
            self.push(dst, src);
        }
    }

    #[cfg(test)]
    pub(super) fn rows(&self, n: usize) -> Vec<&[Id]> {
        (0..n).map(|i| &self[i]).collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn untouched_ports_and_singletons_never_allocate_join_rows() {
        let mut inputs = Inputs::default();
        let n = 4096;
        assert!(inputs[n].is_empty());
        assert!(inputs.slots.is_empty() && inputs.joins.is_empty());
        for i in (0..n).rev() {
            inputs.push(i, (i + 1) % n);
        }
        assert!(inputs.joins.is_empty());
        let original = inputs.clone();
        for i in 0..n {
            inputs.extend(i, [i, i]);
            inputs.truncate(i, 0);
            inputs.extend(i, [i, i, i]);
        }
        assert_eq!(inputs.joins.len(), n);
        for i in 0..n {
            assert_eq!(original[i], [(i + 1) % n]);
            assert_eq!(inputs[i], [i; 3]);
        }
        inputs.reset();
        assert!(inputs.slots.is_empty() && inputs.joins.is_empty());
    }

    #[test]
    fn ordered_inputs_match_dense_rows_across_rollbacks_and_scc_projection() {
        for mut actions in 0..4096 {
            let mut dense = vec![Predecessors::new(); 3];
            let mut compact = Inputs::default();
            for i in 0..6 {
                let (to, from) = (i % 2, (i + 1) % 3);
                match actions % 4 {
                    n @ 0..=1 => {
                        dense[to].truncate(n);
                        compact.truncate(to, n);
                    }
                    n => {
                        for _ in 1..n {
                            dense[to].push(from);
                            compact.push(to, from);
                        }
                    }
                }
                actions /= 4;
                for (i, row) in dense.iter().enumerate() {
                    assert_eq!(&compact[i], row.as_slice());
                }
            }
            let mut rows = compact.take_rows(3);
            assert_eq!(rows, dense);
            assert!(compact.rows(3).iter().all(|s| s.is_empty()));
            rows.swap(0, 2);
            compact.install(rows);
            dense.swap(0, 2);
            for (i, row) in dense.iter().enumerate() {
                assert_eq!(&compact[i], row.as_slice());
            }
        }
    }
}
