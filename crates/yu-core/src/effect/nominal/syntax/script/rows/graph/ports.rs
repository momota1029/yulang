//! Each graph owns its ports. A snapshot may take the empty allocation
//! left by an earlier snapshot in the same group of declarations.
use super::{Arrow, Id, Port, Predecessors};
use std::cell::Cell;
use std::ops::{Deref, DerefMut};
use std::rc::Rc;

// solve_body can probe a graph whose defaults need a second, overlapping
// snapshot. Keep the two largest released allocations, in decreasing order.
// Deeper nesting still works and never grows the number of idle buffers.
type Spares<T> = Rc<Cell<[Vec<T>; 2]>>;

pub(super) struct Ports<T> {
    values: Vec<T>,
    spare: Option<Spares<T>>,
}

impl<T> Default for Ports<T> {
    fn default() -> Self {
        Self {
            values: Vec::new(),
            spare: None,
        }
    }
}

impl<T> Ports<T> {
    pub(super) fn enable_reuse(&mut self) {
        self.spare.get_or_insert_with(Default::default);
    }

    pub(super) fn empty_buffer(&self) -> Self {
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

impl Clone for Ports<Port> {
    fn clone(&self) -> Self {
        let mut copy = self.empty_buffer();
        copy.values.extend(self.values.iter().map(|port| Port {
            before: copy_edges(&port.before),
            ..*port
        }));
        copy
    }
}

impl Clone for Ports<Predecessors> {
    fn clone(&self) -> Self {
        let mut copy = self.empty_buffer();
        copy.values.extend(self.values.iter().map(copy_edges));
        copy
    }
}

impl Clone for Ports<(Id, Arrow)> {
    fn clone(&self) -> Self {
        let mut copy = self.empty_buffer();
        copy.values.extend_from_slice(&self.values);
        copy
    }
}

impl<T> Drop for Ports<T> {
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
            graph.ports[i].before.extend_from_slice(&sources[..i]);
            graph.rows[i].extend_from_slice(&sources[..i]);
        }
        let mut copy = graph.snapshot();
        for i in 0..=sources.len() {
            assert_eq!(copy.ports[i].before.as_slice(), &sources[..i]);
            assert_eq!(copy.rows[i].as_slice(), &sources[..i]);
            copy.ports[i].before.clear();
            copy.rows[i].push(4);
            assert_eq!(graph.ports[i].before.as_slice(), &sources[..i]);
            assert_eq!(graph.rows[i].as_slice(), &sources[..i]);
        }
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
            let inner_storage = (inner.ports.as_ptr(), inner.rows.as_ptr());
            drop(inner);
            let next = g.probe();
            assert_eq!((next.ports.as_ptr(), next.rows.as_ptr()), inner_storage);
            assert_eq!(next.ports.len(), 2);
            assert_eq!(next.ports[x].lower, Bound::NEVER);
            assert_eq!(next.ports[x].upper, None);
            assert!(next.ports[y].before.is_empty());
            assert_eq!(next.rows[b].as_slice(), [a]);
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
            let mut probe = g.probe();
            assert_eq!((probe.ports.as_ptr(), probe.rows.as_ptr()), outer_storage);
            let nested = probe.snapshot();
            assert_eq!((nested.ports.as_ptr(), nested.rows.as_ptr()), inner_storage);
            assert_eq!(probe.ports[0].lower, Bound::NEVER);
            assert!(probe.rows[0].is_empty());
        });
    }
}
