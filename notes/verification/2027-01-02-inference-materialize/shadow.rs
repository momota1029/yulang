// A shadow of the proposed storage. The solver still reads a dense array.
use super::{Bound, Id, Port, ports::Ports};
use std::ops::{Index, IndexMut};

const REAL: u8 = 0;
const EMPTY: u8 = 1;
const ATOM: u8 = 2;
const COLUMN: u8 = 3;

#[derive(Default)]
pub(super) struct Values {
    dense: Ports<Port>,
    shadow: Vec<u8>,
    copied: usize,
    dirty: Vec<bool>,
    original: Vec<Port>,
    changed: Vec<u8>,
    counts: [usize; 12],
}
impl Clone for Values {
    fn clone(&self) -> Self {
        let mut copy = Self {
            dense: self.dense.clone(),
            shadow: self.shadow.clone(),
            copied: self.len(),
            dirty: vec![false; self.len()],
            original: self.dense.to_vec(),
            changed: vec![0; self.len()],
            counts: [0; 12],
        };
        for &kind in &copy.shadow {
            copy.counts[4 + kind as usize] += 1;
        }
        copy
    }
}
impl Drop for Values {
    fn drop(&mut self) {
        self.report();
    }
}
impl Values {
    // Compare before each subsequent mutable borrow of this ID, before
    // truncation and at release. A change restored in one borrow can hide.
    fn sample(&mut self, i: Id) {
        let a = &self.original[i];
        let b = &self.dense[i];
        let meta = a.result != b.result
            || a.flags != b.flags
            || a.sequence != b.sequence
            || a.arrow != b.arrow
            || a.item != b.item
            || a.item_origin != b.item_origin
            || a.written_scalar_result != b.written_scalar_result
            || a.closed_number != b.closed_number;
        self.changed[i] |= u8::from(a.lower != b.lower)
            | (u8::from(a.upper != b.upper) << 1)
            | (u8::from(meta) << 2);
    }
    fn report(&mut self) {
        if self.counts == [0; 12] {
            return;
        }
        let mut blocks = [0; 3];
        for (count, width) in blocks.iter_mut().zip([8, 16, 32]) {
            *count = self
                .shadow
                .chunks_exact(width)
                .filter(|chunk| chunk.iter().all(|&v| v == COLUMN))
                .count();
        }
        eprintln!("PORTS {:?} {:?}", self.counts, blocks);
        if !self.dirty.is_empty() {
            let mut saved = [0; 7];
            for (count, w) in saved.iter_mut().zip([1, 4, 8, 16, 32, 64, 128]) {
                *count = self
                    .dirty
                    .chunks_exact(w)
                    .filter(|c| !c.contains(&true))
                    .count()
                    * w;
            }
            eprintln!(
                "COPY {} {} {} {:?}",
                std::mem::size_of::<Port>(),
                self.dirty.len(),
                usize::from(!self.dirty.contains(&true)),
                saved
            );
            for i in 0..self.copied {
                self.sample(i);
            }
            let mut hist = [0; 8];
            for &mask in &self.changed {
                hist[mask as usize] += 1;
            }
            let touched = self.changed.iter().fold(0, |a, m| a | m);
            eprintln!("MASK {} {} {:?}", self.changed.len(), touched, hist);
            self.original.clear();
            self.changed.clear();
            self.dirty.clear();
        }
        self.counts = [0; 12];
        self.copied = 0;
    }
    pub(super) fn clear(&mut self) {
        self.report();
        self.shadow.clear();
        self.dense.clear();
    }
    pub(super) fn len(&self) -> usize {
        self.dense.len()
    }
    pub(super) fn is_empty(&self) -> bool {
        self.dense.is_empty()
    }
    pub(super) fn enable_reuse(&mut self) {
        self.dense.enable_reuse()
    }
    pub(super) fn push(&mut self, value: Port) {
        self.dense.push(value);
        self.shadow.push(EMPTY);
        self.counts[EMPTY as usize] += 1;
    }
    pub(super) fn literal(&mut self, lower: Bound, column: bool) {
        self.dense.push(Port {
            lower,
            ..Port::default()
        });
        let atom = lower.scalars.sole_atom().map(Bound::scalar) == Some(lower);
        let kind = if !atom {
            REAL
        } else if column {
            COLUMN
        } else {
            ATOM
        };
        self.shadow.push(kind);
        self.counts[kind as usize] += 1;
    }
    fn force(&mut self, i: Id) {
        if i < self.copied {
            self.sample(i);
            self.dirty[i] = true;
        }
        let kind = std::mem::take(&mut self.shadow[i]);
        if kind == COLUMN {
            self.counts[8 + usize::from(i < self.copied)] += 1;
        } else if kind != REAL {
            self.counts[9 + kind as usize] += 1;
        }
    }
    pub(super) fn iter(&self) -> std::slice::Iter<'_, Port> {
        self.dense.iter()
    }
    pub(super) fn iter_mut(&mut self) -> std::slice::IterMut<'_, Port> {
        for i in 0..self.len() {
            self.force(i);
        }
        self.dense.iter_mut()
    }
    pub(super) fn get(&self, i: Id) -> Option<&Port> {
        self.dense.get(i)
    }
    pub(super) fn truncate(&mut self, n: usize) {
        for i in n..self.copied {
            self.sample(i);
        }
        self.shadow.truncate(n);
        self.dense.truncate(n);
        self.copied = self.copied.min(n);
    }
}
impl Index<Id> for Values {
    type Output = Port;
    fn index(&self, i: Id) -> &Port {
        &self.dense[i]
    }
}
impl IndexMut<Id> for Values {
    fn index_mut(&mut self, i: Id) -> &mut Port {
        self.force(i);
        &mut self.dense[i]
    }
}
