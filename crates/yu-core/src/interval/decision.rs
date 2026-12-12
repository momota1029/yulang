//! Fresh.Interval.Rigid.Pair. The graph stores inequalities. Joint
//! pairs record upper bounds with some common lower bound, even if
//! that lower bound is absent from the input (e.g. an arrow result).

use super::{Edge, Id, Node, closure::Closure};
use std::collections::HashSet;

mod depth;
#[cfg(test)]
mod tests;

pub(super) fn checked(nodes: &[Node], edges: &[Edge], fixed: &[bool]) -> Option<Closure> {
    let mut graph = Closure::new(nodes, edges);
    if !direct(nodes, fixed, &graph)? {
        Joint::new(&graph).close(nodes, fixed, &mut graph)?;
    }

    // Any can only flow to another top or a hole. Transitivity has
    // already exposed any rigid upper bound on such a hole.
    if let Some(i) = nodes.iter().position(|n| *n == Node::Any)
        && graph.upper[i].iter().any(|&j| rigid(nodes[j]))
    {
        return None;
    }
    depth::finite(nodes, fixed, &graph).then_some(graph)
}

fn rigid(node: Node) -> bool {
    !matches!(node, Node::Hole(_) | Node::Any)
}

// Pair.Direct.exact. A rigid lower witness already projects to a
// common result by ordinary decomposition. Only a fork of distinct
// rigid uppers needs a witness. Defer unresolved forks to Joint.
// A head conflict already proves rejection (Pair.incompatible).
fn direct(nodes: &[Node], fixed: &[bool], graph: &Closure) -> Option<bool> {
    let mut ready = true;
    for (x, row) in graph.upper.iter().enumerate() {
        let mut heads = row.iter().map(|&i| nodes[i]).filter(|&n| rigid(n));
        let Some(first) = heads.next() else { continue };
        let mut fork = false;
        for next in heads {
            fork = true;
            match (first, next) {
                (Node::Arr(..), Node::Arr(..)) => {}
                (Node::Field(k, _), Node::Field(l, _)) if k == l => ready &= !fixed[k],
                // Interning and unique edges exclude equal atoms.
                _ => return None,
            }
        }
        if ready && fork {
            ready = graph.lower[x].iter().any(|&i| rigid(nodes[i]));
        }
    }
    Some(ready)
}

struct Joint {
    seen: HashSet<Edge>,
    pending: Vec<Edge>,
    partners: Vec<Vec<Id>>,
}

impl Joint {
    fn new(graph: &Closure) -> Self {
        let mut pairs = Self {
            seen: HashSet::new(),
            pending: Vec::new(),
            partners: vec![Vec::new(); graph.upper.len()],
        };
        // The diagonal is implicit. Lifting it along each strict edge
        // yields exactly that edge as an unordered pair.
        for (x, upper) in graph.upper.iter().enumerate() {
            for &y in &upper[1..] {
                pairs.push(x, y);
            }
        }
        pairs
    }

    fn push(&mut self, x: Id, y: Id) {
        if x != y && self.seen.insert((x.min(y), x.max(y))) {
            self.pending.push((x, y));
        }
    }

    fn close(&mut self, nodes: &[Node], fixed: &[bool], graph: &mut Closure) -> Option<()> {
        let mut equal = Vec::new();
        loop {
            while let Some((x, y)) = self.pending.pop() {
                match (nodes[x], nodes[y]) {
                    (Node::Field(k, a), Node::Field(l, b)) if k == l => {
                        self.push(a, b);
                        if fixed[k] {
                            equal.extend([(x, y), (y, x)]);
                        }
                    }
                    (Node::Arr(_, a), Node::Arr(_, b)) => self.push(a, b),
                    (Node::Atom(a), Node::Atom(b)) if a == b => {}
                    (a, b) if rigid(a) && rigid(b) => return None,
                    _ => {}
                }
                for &a in &graph.upper[x][1..] {
                    self.push(a, y);
                }
                for &b in &graph.upper[y][1..] {
                    self.push(x, b);
                }
                self.partners[x].push(y);
                self.partners[y].push(x);
            }
            if equal.is_empty() {
                return Some(());
            }
            // A new inequality may arrive after a related joint pair.
            // Join only these new edges with the processed pairs.
            graph.extend_with(nodes, &equal, |x, y| {
                self.push(x, y);
                for i in 0..self.partners[x].len() {
                    self.push(y, self.partners[x][i]);
                }
            });
            equal.clear();
        }
    }
}
