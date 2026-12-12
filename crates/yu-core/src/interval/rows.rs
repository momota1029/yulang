//! Gather one side of a span, in node ID order, from closure rows.
use super::{Id, Node};

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(super) struct Span {
    pub(super) lo: Vec<Id>,
    pub(super) hi: Vec<Id>,
}

pub(super) struct Rows<'a> {
    pub(super) nodes: &'a [Node],
    pub(super) lower: &'a [Vec<Id>],
    pub(super) upper: &'a [Vec<Id>],
}

impl Rows<'_> {
    pub(super) fn root(&self, i: Id) -> Span {
        Span {
            lo: single(self.nodes, &self.lower[i]),
            hi: single(self.nodes, &self.upper[i]),
        }
    }

    pub(super) fn step(&self, projection: &mut Projection, span: &Span, domain: bool) -> Span {
        let (lo, hi) = if domain {
            (&span.hi, &span.lo)
        } else {
            (&span.lo, &span.hi)
        };
        let source_any = projection.source_any;
        let child = |&i: &Id| match self.nodes[i] {
            Node::Arr(a, b) => Some(if domain { a } else { b }),
            Node::Field(_, x) if !domain => Some(x),
            _ => source_any,
        };
        Span {
            lo: projection.gather(self.nodes, self.lower, lo.iter().filter_map(child)),
            hi: projection.gather(self.nodes, self.upper, hi.iter().filter_map(child)),
        }
    }
}

#[derive(Default)]
pub(super) struct Projection {
    source_any: Option<Id>,
    marked: Vec<bool>,
    keys: Vec<Id>,
    #[cfg(test)]
    reads: usize,
}

impl Projection {
    pub(super) fn new(nodes: &[Node]) -> Self {
        Self {
            source_any: nodes.iter().position(|n| *n == Node::Any),
            ..Self::default()
        }
    }

    // Indexed.Projection.entries_bound and rigid_bound. Reuse one mark
    // array for child rows, then endpoints. Clear just the touched IDs.
    fn gather(
        &mut self,
        nodes: &[Node],
        index: &[Vec<Id>],
        mut keys: impl Iterator<Item = Id>,
    ) -> Vec<Id> {
        let Some(first) = keys.next() else {
            return Vec::new();
        };
        let Some(second) = keys.next() else {
            #[cfg(test)]
            {
                self.reads += index[first].len();
            }
            return single(nodes, &index[first]);
        };
        self.marked.resize(nodes.len(), false);
        for k in [first, second].into_iter().chain(keys) {
            if !self.marked[k] {
                self.marked[k] = true;
                self.keys.push(k);
            }
        }
        for &k in &self.keys {
            self.marked[k] = false;
        }
        let mut out = Vec::new();
        for k in self.keys.drain(..) {
            #[cfg(test)]
            {
                self.reads += index[k].len();
            }
            for &i in &index[k] {
                if !self.marked[i] && rigid(nodes[i]) {
                    self.marked[i] = true;
                    out.push(i);
                }
            }
        }
        for &i in &out {
            self.marked[i] = false;
        }
        out.sort_unstable();
        out
    }
}

fn rigid(n: Node) -> bool {
    !matches!(n, Node::Hole(_) | Node::Any)
}

// A closure row has a unique reflexive entry followed by distinct
// non-reflexive edges. Only a union of rows can have duplicates.
fn single(nodes: &[Node], row: &[Id]) -> Vec<Id> {
    let mut out: Vec<_> = row.iter().copied().filter(|&i| rigid(nodes[i])).collect();
    out.sort_unstable();
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::interval::{Base, Variable, closure::Closure};

    #[test]
    fn shared_child_reads_one_row_and_drops_overlapping_endpoints() {
        let mut nodes = vec![
            Node::Hole(Variable::Ambient(0)),
            Node::Hole(Variable::Ambient(1)),
            Node::Any,
            Node::Atom(Base::Int),
        ];
        nodes.extend((0..64).map(|k| Node::Field(k, 3)));
        let edges: Vec<_> = (4..nodes.len()).flat_map(|i| [(0, i), (1, i)]).collect();
        let graph = Closure::new(&nodes, &edges);
        let mut p = Projection::default();
        let fields: Vec<_> = (4..nodes.len()).collect();
        let same = std::iter::repeat_n(0, 64);
        assert_eq!(p.gather(&nodes, &graph.upper, same), fields);
        assert_eq!(p.reads, 65);
        assert_eq!(
            p.gather(&nodes, &graph.upper, [1, 0, 1].into_iter()),
            fields
        );
        assert_eq!(p.reads, 65 + 2 * 65);
        // A key may also be an endpoint. Neither role may retain a mark.
        assert_eq!(
            p.gather(&nodes, &graph.lower, [6, 4, 6, 2].into_iter()),
            [4, 6]
        );
        assert_eq!(p.gather(&nodes, &graph.lower, [4].into_iter()), [4]);
    }
}
