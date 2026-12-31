//! EffectInputs.trace. A transfer contributes both a normal input
//! and a protected route. The latter often needs only a prefix length.
//! Rewriting normal inputs must leave the protected routes intact.
use super::super::{Id, PortMap, Predecessors};
use super::Inputs;
use std::ops::Index;

const SEPARATE: u8 = u8::MAX;

#[derive(Clone, Default)]
pub(in super::super) struct Rows {
    n: usize,
    inputs: Inputs,
    prefix: Vec<u8>,
    separate: PortMap<Predecessors>,
}

impl Index<Id> for Rows {
    type Output = [Id];

    #[inline]
    fn index(&self, i: Id) -> &[Id] {
        debug_assert!(i < self.n);
        &self.inputs[i]
    }
}

impl Rows {
    pub(in super::super) fn len(&self) -> usize {
        self.n
    }

    pub(in super::super) fn is_empty(&self) -> bool {
        self.n == 0
    }

    pub(in super::super) fn iter(
        &self,
    ) -> impl ExactSizeIterator<Item = &[Id]> + DoubleEndedIterator {
        (0..self.n).map(|i| &self[i])
    }

    pub(in super::super) fn clear(&mut self) {
        self.n = 0;
        self.inputs.reset();
        self.prefix.clear();
        // A single mixed row must not make every subsequent snapshot
        // retain a hash table after buffer reuse across components.
        self.separate = PortMap::default();
    }

    pub(in super::super) fn enable_reuse(&mut self) {
        self.inputs.enable_reuse();
    }

    pub(in super::super) fn new_row(&mut self) -> Id {
        let i = self.n;
        self.n += 1;
        i
    }

    pub(in super::super) fn pop_empty(&mut self) {
        let i = self.n - 1;
        debug_assert!(self[i].is_empty() && self.forwarding(i).is_none());
        self.inputs.slots.truncate(i);
        self.n = i;
    }

    #[inline]
    pub(in super::super) fn include(&mut self, from: Id, to: Id) {
        debug_assert!(to < self.n);
        self.inputs.push(to, from);
    }

    pub(in super::super) fn forward(&mut self, from: Id, to: Id) {
        if to >= self.prefix.len() {
            self.prefix.resize(to + 1, 0);
        }
        let n = self.prefix[to];
        if n < SEPARATE - 1 && usize::from(n) == self[to].len() {
            self.prefix[to] = n + 1;
        } else {
            self.detach(to).push(from);
        }
        self.include(from, to);
    }

    pub(in super::super) fn has_transfers(&self) -> bool {
        // Only forward extends this table, and forwarding is never erased.
        !self.prefix.is_empty()
    }

    #[inline]
    pub(in super::super) fn forwarding(&self, to: Id) -> Option<&[Id]> {
        match *self.prefix.get(to)? {
            0 => None,
            SEPARATE => Some(&self.separate[&to]),
            n => Some(&self[to][..usize::from(n)]),
        }
    }

    #[cfg(test)]
    pub(in super::super) fn transfers(&self) -> impl Iterator<Item = (Id, &[Id])> {
        (0..self.prefix.len()).filter_map(|i| Some((i, self.forwarding(i)?)))
    }

    fn detach(&mut self, to: Id) -> &mut Predecessors {
        let n = std::mem::replace(&mut self.prefix[to], SEPARATE);
        self.separate.entry(to).or_insert_with(|| {
            debug_assert_ne!(n, SEPARATE);
            Predecessors::from_slice(&self.inputs[to][..usize::from(n)])
        })
    }

    fn preserve(&mut self, i: Id) {
        if let Some(&n) = self.prefix.get(i)
            && n != 0
            && n != SEPARATE
        {
            self.detach(i);
        }
    }

    pub(in super::super) fn erase(&mut self, i: Id) {
        self.preserve(i);
        self.inputs.truncate(i, 0);
    }

    pub(in super::super) fn append_inputs(&mut self, from: Id, to: Id) {
        for j in 0..self[from].len() {
            self.include(self[from][j], to);
        }
    }

    pub(in super::super) fn move_inputs(&mut self, from: Id, to: Id) {
        if from == to || self[from].is_empty() {
            return;
        }
        if self[to].is_empty() {
            self.preserve(from);
            self.inputs.prepare(to + 1);
            self.inputs.slots.swap(from, to);
        } else {
            self.append_inputs(from, to);
            self.erase(from);
        }
    }

    // The SCC projection can replace every normal input list.
    pub(in super::super) fn take_rows(&mut self) -> Vec<Predecessors> {
        for i in 0..self.prefix.len() {
            self.preserve(i);
        }
        self.inputs.take_rows(self.n)
    }

    pub(in super::super) fn install(&mut self, rows: Vec<Predecessors>) {
        debug_assert_eq!(rows.len(), self.n);
        self.inputs.install(rows);
    }
}

#[cfg(test)]
impl std::fmt::Debug for Rows {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_list().entries(self.iter()).finish()
    }
}

#[cfg(test)]
impl Rows {
    pub(in super::super) fn as_ptr(&self) -> *const Id {
        self.inputs.slots.as_ptr()
    }

    pub(in super::super) fn capacity(&self) -> usize {
        self.inputs.slots.capacity()
    }

    pub(in super::super) fn reserve(&mut self, extra: usize) {
        self.inputs.slots.reserve(extra);
    }

    pub(in super::super) fn extend(&mut self, i: Id, sources: impl IntoIterator<Item = Id>) {
        self.inputs.extend(i, sources);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn both_views_after_each_edit_match_independent_lists() {
        for mut code in 0..8usize.pow(5) {
            let mut rows = Rows::default();
            let mut normal = [vec![], vec![]];
            let mut routes = [vec![], vec![]];
            for i in 0..3 {
                assert_eq!(rows.new_row(), i);
            }
            for step in 0..5 {
                let op = code % 8;
                code /= 8;
                let i = op % 2;
                let j = 1 - i;
                match op / 2 {
                    0 => {
                        rows.include(2, i);
                        normal[i].push(2);
                    }
                    1 => {
                        rows.forward(j, i);
                        normal[i].push(j);
                        routes[i].push(j);
                    }
                    2 => {
                        rows.move_inputs(i, j);
                        let moved = std::mem::take(&mut normal[i]);
                        normal[j].extend(moved);
                    }
                    _ => {
                        rows.erase(i);
                        rows.append_inputs(j, i);
                        normal[i] = normal[j].clone();
                    }
                }
                if step == 2 {
                    let mut dense = rows.take_rows();
                    dense.swap(0, 1);
                    rows.install(dense);
                    normal.swap(0, 1);
                }
                let mut count = 0;
                for k in 0..2 {
                    assert_eq!(rows[k], normal[k]);
                    let xs = &routes[k];
                    count += usize::from(!xs.is_empty());
                    assert_eq!(
                        rows.forwarding(k),
                        (!xs.is_empty()).then_some(xs.as_slice())
                    );
                }
                assert_eq!(rows.transfers().count(), count);
                assert_eq!(rows.has_transfers(), count != 0);
            }
        }
    }

    #[test]
    fn a_full_prefix_splits_on_the_next_transfer_and_keeps_duplicates() {
        let mut rows = Rows::default();
        for _ in 0..1000 {
            rows.new_row();
        }
        assert_eq!(rows.capacity(), 0);
        for _ in 0..SEPARATE - 1 {
            rows.forward(12, 24);
        }
        assert!(rows.separate.is_empty());
        assert_eq!(rows[24].as_ptr(), rows.forwarding(24).unwrap().as_ptr());
        let mut fork = rows.clone();
        fork.forward(12, 24);
        assert_eq!(fork.separate.len(), 1);
        fork.include(3, 24);
        fork.move_inputs(24, 24);
        fork.move_inputs(24, 13);
        assert_eq!(fork[13].len(), 256);
        assert_eq!(fork[13][255], 3);
        assert!(fork[24].is_empty());
        assert_eq!(fork.forwarding(24).unwrap(), [12; 255]);
        assert!(fork.forwarding(13).is_none());
        assert_eq!(rows.forwarding(24).unwrap(), [12; 254]);
        rows.clear();
        assert!(!rows.has_transfers());
        assert_eq!(rows.new_row(), 0);
        rows.pop_empty();
        assert!(rows.is_empty());
    }
}
