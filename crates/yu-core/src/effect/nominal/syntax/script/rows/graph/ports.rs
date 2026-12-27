//! Each graph owns its ports. A snapshot may take the empty allocation
//! left by an earlier snapshot in the same group of declarations.
use std::cell::Cell;
use std::ops::{Deref, DerefMut};
use std::rc::Rc;

#[derive(Default)]
pub(super) struct Ports<T> {
    values: Vec<T>,
    spare: Option<Rc<Cell<Vec<T>>>>,
}

impl<T> Ports<T> {
    pub(super) fn enable_reuse(&mut self) {
        self.spare.get_or_insert_with(Default::default);
    }

    pub(super) fn empty_buffer(&self) -> Self {
        Self {
            values: self.spare.as_deref().map(Cell::take).unwrap_or_default(),
            spare: self.spare.clone(),
        }
    }
}

impl<T: Clone> Clone for Ports<T> {
    fn clone(&self) -> Self {
        let mut copy = self.empty_buffer();
        copy.values.extend_from_slice(&self.values);
        copy
    }
}

impl<T> Drop for Ports<T> {
    fn drop(&mut self) {
        let Some(slot) = &self.spare else { return };
        // Nested probes can finish in either order. Keep only the larger
        // buffer, never its bounds, predecessors or spilled edge lists.
        let mut spare = slot.take();
        if spare.capacity() < self.values.capacity() {
            self.values.clear();
            std::mem::swap(&mut spare, &mut self.values);
        }
        slot.set(spare);
    }
}

#[cfg(test)]
impl<T: std::fmt::Debug> std::fmt::Debug for Ports<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.values.fmt(f)
    }
}

impl<T> Deref for Ports<T> {
    type Target = Vec<T>;

    fn deref(&self) -> &Vec<T> {
        &self.values
    }
}

impl<T> DerefMut for Ports<T> {
    fn deref_mut(&mut self) -> &mut Vec<T> {
        &mut self.values
    }
}

#[cfg(test)]
mod tests {
    use super::super::{Base, Bound, Buffers, Graph};

    #[test]
    fn overlapping_snapshots_reuse_only_released_storage() {
        let mut buffers = Buffers::default();
        let (ports, rows) = buffers.use_for(Graph::default(), |g| {
            let x = g.port();
            let y = g.port();
            let a = g.row();
            let b = g.row();
            g.include(a, b);
            let mut outer = g.probe();
            outer.supply(x, Bound::scalar(Base::Int));
            outer.ports[y].before.push(x);
            for _ in 0..32 {
                outer.port();
                outer.row();
            }
            let mut inner = outer.snapshot();
            inner.require(x, Bound::scalar(Base::Str));
            inner.rows[b].clear();
            assert_ne!(outer.ports.as_ptr(), inner.ports.as_ptr());
            assert_eq!(outer.ports[x].upper, None);
            assert_eq!(outer.rows[b].as_slice(), [a]);
            let pointers = (inner.ports.as_ptr(), inner.rows.as_ptr());
            drop(inner);
            let next = g.probe();
            assert_eq!((next.ports.as_ptr(), next.rows.as_ptr()), pointers);
            assert_eq!(next.ports.len(), 2);
            assert_eq!(next.ports[x].lower, Bound::NEVER);
            assert_eq!(next.ports[x].upper, None);
            assert!(next.ports[y].before.is_empty());
            assert_eq!(next.rows[b].as_slice(), [a]);
            outer.ports.reserve(next.ports.capacity() + 1);
            outer.rows.reserve(next.rows.capacity() + 1);
            drop(next);
            let pointers = (outer.ports.as_ptr(), outer.rows.as_ptr());
            drop(outer);
            pointers
        });
        // A new component starts at zero, even if an earlier probe
        // materialized many ports and rows before it was discarded.
        buffers.use_for(Graph::default(), |g| {
            assert_eq!(g.port(), 0);
            assert_eq!(g.row(), 0);
            let probe = g.probe();
            assert_eq!(probe.ports.as_ptr(), ports);
            assert_eq!(probe.rows.as_ptr(), rows);
            assert_eq!(probe.ports[0].lower, Bound::NEVER);
            assert!(probe.rows[0].is_empty());
        });
    }
}
