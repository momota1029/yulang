//! Lower evidence for an operator depends only on its predecessors.
//! Retain both endpoints: grouping an unresolved dictionary can observe
//! its associated output even when no comparison reads that result.
use super::{Graph, Id, Predecessors};
use crate::recursive::graph::{Group, partition};

pub(super) struct Inputs {
    pub index: Vec<Id>,
    pub members: Vec<Group>,
}

impl Inputs {
    pub fn new(g: &Graph) -> Self {
        // Each request contributes two endpoints. When the seed stream
        // alone covers a full scan in length, partition the borrowed
        // predecessor lists directly, without copying or renumbering.
        if g.operators.len() + g.comparisons.len() >= g.ports.len().div_ceil(2) {
            let full = partition(&g.ports, std::iter::empty());
            return Self {
                index: full.index,
                members: full.members,
            };
        }
        let roots = g
            .operators
            .iter()
            .flat_map(|&(a, b, _)| [a, b])
            .chain(g.comparisons.iter().flat_map(|&(a, b, _)| [a, b]));
        Self::collect(g, roots)
    }

    fn collect(g: &Graph, roots: impl Iterator<Item = Id>) -> Self {
        let mut index = vec![Id::MAX; g.ports.len()];
        let mut ports = Vec::with_capacity(roots.size_hint().0);
        let mut local = |id: Id, ports: &mut Vec<Id>| {
            if index[id] == Id::MAX {
                index[id] = ports.len();
                ports.push(id);
            }
            index[id]
        };
        for root in roots {
            local(root, &mut ports);
        }
        // A predecessor-closed subgraph contains every path starting at
        // its roots, including entire cycles. Keep the temporary division
        // edges here, before deciding which numerical transfers to emit.
        // Use the empty predecessor storage released by a previous
        // snapshot. Only the compact rows are copied into this buffer.
        let mut rows = g.rows.empty_buffer();
        rows.reserve(ports.len());
        while let Some(&port) = ports.get(rows.len()) {
            let mut row = Predecessors::new();
            for &source in &g.ports[port].before {
                row.push(local(source, &mut ports));
            }
            rows.push(row);
        }
        let mut members = partition(&rows, std::iter::empty()).members;
        for (component, group) in members.iter_mut().enumerate() {
            for id in group {
                *id = ports[*id];
                index[*id] = component;
            }
        }
        Self { index, members }
    }

    // A live input outside the slice still triggers the graph-wide
    // upper-bound pass. Its value cannot reach any dictionary here.
    pub fn seed(&self, id: Id) -> Id {
        self.index[id].min(self.members.len())
    }
}

#[cfg(test)]
mod tests {
    use super::super::{Arithmetic, Base, Bound, Comparison, UpperDelta};
    use super::*;

    #[test]
    fn every_three_port_slice_keeps_exactly_the_upstream_components() {
        for bits in 0..512 {
            let edges: Vec<Predecessors> = (0..3)
                .map(|i| (0..3).filter(|j| bits & (1 << (3 * i + j)) != 0).collect())
                .collect();
            let full = partition(&edges, std::iter::empty());
            let mut g = Graph::default();
            for row in &edges {
                let id = g.port();
                g.ports[id].before = row.clone();
            }
            for mask in 0..8 {
                let roots = (0..3).filter(|i| mask & (1 << i) != 0);
                let inputs = Inputs::collect(&g, roots.clone());
                let mut reached = [false; 3];
                for i in roots {
                    reached[i] = true;
                }
                for _ in 0..3 {
                    for (i, row) in edges.iter().enumerate() {
                        if reached[i] {
                            for &j in row {
                                reached[j] = true;
                            }
                        }
                    }
                }
                for (i, &included) in reached.iter().enumerate() {
                    if !included {
                        assert_eq!(inputs.seed(i), inputs.members.len());
                        continue;
                    }
                    let group = inputs.index[i];
                    let expected = &full.members[full.index[i]];
                    assert_eq!(inputs.members[group].len(), expected.len());
                    assert!(expected.iter().all(|j| inputs.members[group].contains(j)));
                    for &j in &edges[i] {
                        assert!(inputs.index[j] <= group);
                    }
                }
            }
        }
    }

    #[test]
    fn an_unrelated_open_parameter_still_starts_upper_propagation() {
        let mut g = Graph::default();
        let source = g.port();
        let input = g.port();
        g.ports[input].before.push(source);
        let cap = Bound::scalar(Base::Int);
        g.require(input, cap);
        let row = g.row();
        let output = g.port();
        let member = g.arrow(input, output, row);
        g.members.push(member);
        let carrier = g.literal(cap);
        g.request(carrier, carrier, Arithmetic::Add);
        assert_eq!(g.resolve_operators(&mut UpperDelta::default()), Some(true));
        assert_eq!(g.ports[source].upper, Some(cap));
        assert!(g.operators.is_empty());
    }

    #[test]
    fn structural_evidence_follows_the_declared_interface_only() {
        for direct in [false, true] {
            let mut g = Graph::default();
            let receiver = g.literal(Bound::scalar(Base::Int));
            let output = g.port();
            let row = g.row();
            let callback = g.arrow(receiver, output, row);
            let source = g.port();
            g.structure_bound(source, callback);
            let alias = g.port();
            g.ports[alias].before.push(source);
            // Only an explicit structural bound on the projection can
            // expose the receiver as an open callback parameter here.
            g.projections.push(if direct { source } else { alias });
            g.request(receiver, receiver, Arithmetic::Add);
            assert_eq!(g.resolve_operators(&mut UpperDelta::default()), Some(true));
            assert_eq!(g.operators.len(), usize::from(direct));
            assert_eq!(g.ports[alias].before.as_slice(), [source]);
        }
    }

    #[test]
    fn a_joined_division_supplies_a_comparison_in_sparse_and_dense_graphs() {
        for extra in [0, 24] {
            let mut g = Graph::default();
            let a = g.literal(Bound::scalar(Base::Int));
            let b = g.literal(Bound::scalar(Base::Int));
            let input = g.port();
            let out = g.port();
            for _ in 0..extra {
                g.port();
            }
            g.ports[input].before.extend([a, b]);
            g.request(input, out, Arithmetic::Div);
            g.comparisons.push((out, out, Comparison::Equality));
            assert_eq!(g.resolve_operators(&mut UpperDelta::default()), Some(true));
            assert_eq!(g.ports[input].before.as_slice(), [a, b]);
            assert_eq!(g.ports[out].before.as_slice(), [input]);
            assert_eq!(g.ports[out].lower, Bound::scalar(Base::Rat));
            assert_eq!(g.ports[out].upper, Some(Bound::scalar(Base::Float)));
            assert!(g.operators.is_empty());
        }
    }
}
