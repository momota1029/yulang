//! ValueCheckpoint.Versions.trace. Share each backing array independently.
//! Only the last owner of a buffer can return its allocation to the pool.
use super::Predecessors;
use super::sites::SiteTable;
use std::cell::Cell;
use std::ops::{Deref, DerefMut};
use std::rc::Rc;

// solve_body can probe a graph whose defaults need a second, overlapping
// snapshot. Keep the two largest released allocations, in decreasing order.
// Deeper nesting still works and never grows the number of idle buffers.
type Spares<T> = Rc<Cell<[Vec<T>; 2]>>;

struct Buffer<T> {
    values: Vec<T>,
    spare: Option<Spares<T>>,
}

impl<T> Default for Buffer<T> {
    fn default() -> Self {
        Self {
            values: Vec::new(),
            spare: None,
        }
    }
}

impl<T> Buffer<T> {
    fn empty_buffer(&self) -> Self {
        let values = self.spare.as_ref().map_or_else(Vec::new, |slot| {
            let [first, second] = slot.take();
            slot.set([second, Vec::new()]);
            first
        });
        Self {
            values,
            spare: self.spare.clone(),
        }
    }
}

// Probes copy many unconnected ports. Predecessors contain only port
// numbers. Copy the populated slice, without an element iterator or
// a heap allocation for the common one- and two-edge rows.
#[inline]
fn copy_edges(edges: &Predecessors) -> Predecessors {
    if edges.is_empty() {
        Predecessors::new()
    } else {
        Predecessors::from_slice(edges)
    }
}

impl Clone for Buffer<Predecessors> {
    fn clone(&self) -> Self {
        let mut copy = self.empty_buffer();
        copy.values.extend(self.values.iter().map(copy_edges));
        copy
    }
}

impl<T: Copy> Buffer<T> {
    fn duplicate(&self) -> Self {
        let mut copy = self.empty_buffer();
        copy.values.extend_from_slice(&self.values);
        copy
    }
}

impl Clone for Buffer<super::Port> {
    fn clone(&self) -> Self {
        self.duplicate()
    }
}

impl<T: Copy> Clone for Buffer<(super::Id, super::Arrow<T>)> {
    fn clone(&self) -> Self {
        self.duplicate()
    }
}

impl Clone for Buffer<super::Id> {
    fn clone(&self) -> Self {
        self.duplicate()
    }
}

impl<T> Drop for Buffer<T> {
    fn drop(&mut self) {
        let Some(slot) = &self.spare else { return };
        // Never retain bounds, predecessors or spilled edge lists.
        self.values.clear();
        let mut spare = slot.take();
        for saved in &mut spare {
            if self.values.capacity() > saved.capacity() {
                std::mem::swap(saved, &mut self.values);
            }
        }
        slot.set(spare);
    }
}

pub(super) struct Ports<T>(SiteTable<Buffer<T>>);

impl<T> Default for Ports<T> {
    fn default() -> Self {
        Self(SiteTable::default())
    }
}

impl<T> Ports<T> {
    pub(super) fn enable_reuse(&mut self) {
        if let SiteTable::Local(buffer) = &mut self.0 {
            buffer.spare.get_or_insert_with(Default::default);
            if !buffer.values.is_empty() {
                self.0.share();
            }
        }
    }

    // Clearing a discarded branch must not detach a populated buffer.
    pub(super) fn clear(&mut self) {
        match &mut self.0 {
            SiteTable::Local(b) => b.values.clear(),
            SiteTable::Shared(b) => match Rc::get_mut(b) {
                Some(unique) => unique.values.clear(),
                None => self.0 = SiteTable::Local(b.empty_buffer()),
            },
        }
    }
}

impl<T> Clone for Ports<T>
where
    Buffer<T>: Clone,
{
    fn clone(&self) -> Self {
        Self(self.0.clone())
    }
}

#[cfg(test)]
impl<T: std::fmt::Debug> std::fmt::Debug for Ports<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.0.values.fmt(f)
    }
}

impl<T> Deref for Ports<T> {
    type Target = Vec<T>;

    #[inline]
    fn deref(&self) -> &Vec<T> {
        &self.0.values
    }
}

impl<T> DerefMut for Ports<T>
where
    Buffer<T>: Clone,
{
    #[inline]
    fn deref_mut(&mut self) -> &mut Vec<T> {
        &mut self.0.edit().values
    }
}

#[cfg(test)]
mod tests {
    use super::super::{Base, Bound, Buffers, Graph};

    #[test]
    fn arrow_seeds_follow_each_snapshot_across_out_of_order_declarations() {
        use super::super::{Arrow, shape::Shape};
        let mut buffers = Buffers::default();
        for mask in 0..64 {
            buffers.use_for(Graph::default(), |g| {
                assert!(g.arrows.is_empty());
                for _ in 0..10 {
                    g.port();
                    g.row();
                }
                let declaration = |i| Arrow { input: 6 + i % 2, output: 8 + i % 2, latent: i };
                for i in [5, 3, 1, 4, 0, 2] {
                    if mask & (1 << i) != 0 {
                        g.install_arrow(i, declaration(i));
                    }
                }
                let mut fork = g.snapshot();
                for i in 0..6 {
                    if mask & (1 << i) == 0 {
                        fork.install_arrow(i, declaration(i));
                    }
                }
                for (graph, bits) in [(&*g, mask), (&fork, 63)] {
                    let shapes = graph.initial_shapes();
                    for i in 0..10 {
                        if bits & (1 << i) == 0 {
                            assert!(graph.arrow_at(i).is_none() && shapes.unstructured(i));
                        } else {
                            let Arrow {input, output, latent} = graph.arrow_at(i).unwrap();
                            assert_eq!((input, output, latent), (6 + i % 2, 8 + i % 2, i));
                            assert!(matches!(shapes.head(i), Shape::Arrow(x, y) if (x, y) == (input, output)));
                        }
                    }
                }
            });
        }
    }

    #[test]
    fn snapshots_keep_order_and_own_both_inline_and_spilled_edges() {
        let mut graph = Graph::default();
        for _ in 0..5 {
            graph.port();
            graph.row();
        }
        let sources = [0, 1, 0, 2];
        for i in 0..=sources.len() {
            graph.before.extend(i, sources[..i].iter().copied());
            graph.rows.extend(i, sources[..i].iter().copied());
        }
        let mut copy = graph.snapshot();
        for i in 0..=sources.len() {
            assert_eq!(&copy.before[i], &sources[..i]);
            assert_eq!(&copy.rows[i], &sources[..i]);
            copy.before.truncate(i, 0);
            copy.rows.include(4, i);
            assert_eq!(&graph.before[i], &sources[..i]);
            assert_eq!(&graph.rows[i], &sources[..i]);
        }
    }

    #[test]
    fn many_live_probes_share_even_the_spilled_rows_until_a_real_edit() {
        let mut g = Graph::default();
        let source = g.port();
        let dst = g.port();
        let row = g.row();
        for _ in 0..1024 {
            let i = g.port();
            let r = g.row();
            g.arrow(source, i, r);
            g.direct_stage(super::super::Arrow {
                input: i,
                output: dst,
                latent: r,
            });
            g.before.push(dst, i);
            g.include(r, row);
        }
        let mut probes: Vec<_> = (0..64).map(|_| g.decision_probe()).collect();
        for probe in &mut probes {
            probe.before.truncate(dst, 1024);
            assert_eq!(probe.ports.as_ptr(), g.ports.as_ptr());
            assert_eq!(probe.arrows.as_ptr(), g.arrows.as_ptr());
            assert_eq!(probe.direct.stages.as_ptr(), g.direct.stages.as_ptr());
            assert_eq!(probe.before[dst].as_ptr(), g.before[dst].as_ptr());
            assert_eq!(probe.rows[row].as_ptr(), g.rows[row].as_ptr());
        }
        // Appending to an existing join leaves the position table shared.
        for (i, probe) in probes.iter_mut().enumerate() {
            probe.include(i + 1, row);
            assert_eq!(probe.rows.as_ptr(), g.rows.as_ptr());
            assert_ne!(probe.rows[row].as_ptr(), g.rows[row].as_ptr());
            assert_eq!(probe.rows[row].last(), Some(&(i + 1)));
            assert_eq!(probe.ports.as_ptr(), g.ports.as_ptr());
        }
        assert_eq!(g.rows[row].len(), 1024);
    }

    #[test]
    fn parent_and_siblings_can_edit_and_retire_in_any_order() {
        let mut pool = Buffers::default();
        let (mut child, mut grandchild) = pool.use_for(Graph::default(), |g| {
            for _ in 0..8 {
                g.port();
                g.row();
            }
            g.arrow(0, 1, 2);
            g.before.extend(5, [0, 1, 0]);
            g.forward(0, 5);
            g.include(1, 5);
            let mut child = g.snapshot();
            let grandchild = child.snapshot();
            for other in [&child, &grandchild] {
                assert_eq!(g.ports.as_ptr(), other.ports.as_ptr());
                assert_eq!(g.arrows.as_ptr(), other.arrows.as_ptr());
                assert_eq!(g.before[5].as_ptr(), other.before[5].as_ptr());
                assert_eq!(g.rows.as_ptr(), other.rows.as_ptr());
            }
            // Write the parent first. Its siblings still share all arrays.
            g.supply(4, Bound::scalar(Base::Int));
            g.before.push(5, 2);
            g.rows.move_inputs(5, 6);
            assert_eq!(&g.rows[6], [0, 1]);
            assert_eq!(g.forwarding(5), Some(&[0][..]));
            assert_eq!(child.ports.as_ptr(), grandchild.ports.as_ptr());
            assert_eq!(child.arrows.as_ptr(), g.arrows.as_ptr());
            assert_ne!(g.ports.as_ptr(), child.ports.as_ptr());
            assert_eq!(&child.before[5], [0, 1, 0]);
            assert_eq!(&child.rows[5], [0, 1]);
            assert!(child.rows[6].is_empty());
            (child, grandchild)
        });
        // Reuse the parent's allocations while the children are live.
        pool.use_for(Graph::default(), |fresh| {
            assert_eq!(fresh.port(), 0);
            assert_eq!(fresh.row(), 0);
            assert!(fresh.arrows.is_empty());
            fresh.supply(0, Bound::scalar(Base::Str));
            child.before.truncate(5, 1);
            child.rows.erase(5);
            child.arrow(3, 4, 6);
            grandchild.forward(7, 5);
            grandchild.require(4, Bound::scalar(Base::Bool));
            assert_eq!(child.ports[4].upper, None);
            assert_eq!(grandchild.ports[4].lower, Bound::NEVER);
            assert_eq!(&child.before[5], [0]);
            assert_eq!(&grandchild.before[5], [0, 1, 0]);
            assert!(child.rows[5].is_empty());
            assert_eq!(&grandchild.rows[5], [0, 1, 7]);
            assert_eq!(child.forwarding(5), Some(&[0][..]));
            assert_eq!(grandchild.forwarding(5), Some(&[0, 7][..]));
            assert_eq!(child.arrows.len(), 2);
            assert_eq!(grandchild.arrows.len(), 1);
            assert_eq!(fresh.ports[0].lower, Bound::scalar(Base::Str));
        });
    }

    #[test]
    fn overlapping_snapshots_reuse_only_released_storage() {
        let mut buffers = Buffers::default();
        let (outer_storage, inner_storage) = buffers.use_for(Graph::default(), |g| {
            let x = g.port();
            let y = g.port();
            let a = g.row();
            let b = g.row();
            g.include(a, b);
            let mut outer = g.probe();
            outer.supply(x, Bound::scalar(Base::Int));
            outer.before.push(y, x);
            for _ in 0..32 {
                outer.port();
                outer.row();
            }
            let mut inner = outer.snapshot();
            inner.require(x, Bound::scalar(Base::Str));
            inner.rows.erase(b);
            assert_ne!(outer.ports.as_ptr(), inner.ports.as_ptr());
            assert_eq!(outer.ports[x].upper, None);
            assert_eq!(&outer.rows[b], [a]);
            let inner_storage = (inner.ports.as_ptr(), inner.rows.as_ptr());
            drop(inner);
            let mut next = g.probe();
            assert_eq!(next.ports.as_ptr(), g.ports.as_ptr());
            assert_eq!(next.rows.as_ptr(), g.rows.as_ptr());
            next.ports.reserve(0);
            next.rows.reserve(0);
            assert_eq!((next.ports.as_ptr(), next.rows.as_ptr()), inner_storage);
            assert_eq!(next.ports.len(), 2);
            assert_eq!(next.ports[x].lower, Bound::NEVER);
            assert_eq!(next.ports[x].upper, None);
            assert!(next.before[y].is_empty());
            assert_eq!(&next.rows[b], [a]);
            outer.ports.reserve(next.ports.capacity() + 1);
            outer.rows.reserve(next.rows.capacity() + 1);
            drop(next);
            let outer_storage = (outer.ports.as_ptr(), outer.rows.as_ptr());
            drop(outer);
            (outer_storage, inner_storage)
        });
        // A new component starts at zero, even if an earlier probe
        // materialized many ports and rows before it was discarded.
        buffers.use_for(Graph::default(), |g| {
            assert_eq!(g.port(), 0);
            assert_eq!(g.row(), 0);
            let source = g.row();
            g.include(source, 0);
            let mut probe = g.probe();
            assert_eq!(probe.ports.as_ptr(), g.ports.as_ptr());
            assert_eq!(probe.rows.as_ptr(), g.rows.as_ptr());
            probe.rows.erase(0);
            probe.ports.reserve(0);
            assert_eq!((probe.ports.as_ptr(), probe.rows.as_ptr()), outer_storage);
            let mut nested = probe.snapshot();
            assert_eq!(nested.rows.as_ptr(), probe.rows.as_ptr());
            nested.ports.reserve(0);
            nested.rows.reserve(0);
            assert_eq!((nested.ports.as_ptr(), nested.rows.as_ptr()), inner_storage);
            assert_eq!(&g.rows[0], [source]);
            assert_eq!(probe.ports[0].lower, Bound::NEVER);
            assert!(probe.rows[0].is_empty());
        });
    }
}
