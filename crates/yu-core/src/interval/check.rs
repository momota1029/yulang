//! Validate the original inequalities after simultaneous substitution.
//! This pass consults no closure edges or inferred shape assumptions.

use super::{Arena, Edge, Id, Node};
use std::collections::HashSet;

pub(super) fn substitute(nodes: &[Node], assignment: &[Id], values: &mut Arena) -> Vec<Id> {
    let mut out = Vec::with_capacity(nodes.len());
    for (i, &node) in nodes.iter().enumerate() {
        let value = match node {
            Node::Hole(_) => assignment[i],
            Node::Field(k, a) => values.intern(Node::Field(k, out[a])),
            Node::Arr(a, b) => values.intern(Node::Arr(out[a], out[b])),
            Node::Atom(_) | Node::Any => values.intern(node),
        };
        out.push(value);
    }
    out
}

pub(super) fn accepts(edges: &[Edge], resolved: &[Id], nodes: &[Node], fixed: &[bool]) -> bool {
    let mut todo: Vec<_> = edges
        .iter()
        .map(|&(a, b)| (resolved[a], resolved[b]))
        .collect();
    let mut seen = HashSet::new();
    while let Some((a, b)) = todo.pop() {
        // Hash-consing makes identity a complete structural equality test.
        if a == b || nodes[b] == Node::Any || !seen.insert((a, b)) {
            continue;
        }
        match (nodes[a], nodes[b]) {
            (Node::Field(k, x), Node::Field(l, y)) if k == l && !fixed[k] => todo.push((x, y)),
            (Node::Arr(x, y), Node::Arr(u, v)) => {
                todo.push((u, x));
                todo.push((y, v));
            }
            _ => return false,
        }
    }
    true
}
