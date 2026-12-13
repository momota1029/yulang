//! Positive information for dispatch and normalized open bounds for
//! generalization. Recursive source groups have covariant fields.

use std::collections::{HashMap, HashSet};

use super::{Id, Node, Source, Term, Variable, closure::Closure, decision};

pub(crate) type Bounds = Vec<(Term, Term)>;

pub(crate) fn heads(bounds: &Bounds) -> HashMap<u64, HashSet<&str>> {
    let (source, edges) = lower(bounds);
    let nodes = &source.arena.nodes;
    let graph = Closure::new(nodes, &edges);
    let labels = source.names();
    let mut result = HashMap::new();
    for (i, n) in nodes.iter().enumerate() {
        let Node::Hole(Variable::Ambient(slot)) = n else {
            continue;
        };
        for &j in &graph.lower[i] {
            if let Node::Field(k, _) = nodes[j]
                && k != super::NUMBER
            {
                result
                    .entry(*slot)
                    .or_insert_with(HashSet::new)
                    .insert(labels[k]);
            }
        }
    }
    result
}

/// Save bounds after validation, never the candidate assignment.
/// In a consistent closed graph the only residual edges are nontrivial
/// bounds touching a hole. An upper bound of Any imposes no constraint.
pub(crate) fn generalize(bounds: &Bounds) -> Option<Bounds> {
    let (source, edges) = lower(bounds);
    let nodes = &source.arena.nodes;
    let graph = decision::checked(nodes, &edges, &vec![false; source.labels.len() + 1])?;
    let labels = source.names();
    let mut table = Vec::new();
    for (i, targets) in graph.upper.iter().enumerate() {
        for &j in targets {
            if i != j
                && nodes[j] != Node::Any
                && (matches!(nodes[i], Node::Hole(_)) || matches!(nodes[j], Node::Hole(_)))
            {
                table.push((source.term(&labels, i), source.term(&labels, j)));
            }
        }
    }
    Some(table)
}

fn lower(bounds: &Bounds) -> (Source<'_>, Vec<(Id, Id)>) {
    let mut source = Source::default();
    let mut edges = Vec::with_capacity(bounds.len());
    source.append(bounds, Variable::Ambient, &mut edges);
    (source, edges)
}

impl<'a> Source<'a> {
    fn names(&self) -> Vec<&'a str> {
        let mut names = vec![""; self.labels.len() + 1];
        for (&label, &id) in &self.labels {
            names[id] = label;
        }
        names
    }

    fn term(&self, names: &[&str], i: Id) -> Term {
        let child = |j| Box::new(self.term(names, j));
        match self.arena.nodes[i] {
            Node::Hole(Variable::Ambient(i)) => Term::Hole(i),
            Node::Hole(_) => unreachable!("projection uses one flat namespace"),
            Node::Atom(b) => Term::Atom(b),
            Node::Any => Term::Any,
            Node::Field(super::NUMBER, a) => {
                Term::Atom(super::numeric_tag(a, |id| self.arena.nodes[id]))
            }
            Node::Field(k, a) => Term::Field(names[k].to_owned(), child(a)),
            Node::Arr(a, b) => Term::Arr(child(a), child(b)),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::interval::{
        Base::{Bool, Int},
        Term::*,
    };

    #[test]
    fn projection_preserves_open_equalities_and_decomposes_arrows() {
        let arrow = |x, y| Arr(Box::new(x), Box::new(y));
        let table = generalize(&vec![
            (arrow(Hole(3), Hole(1)), arrow(Atom(Int), Hole(2))),
            (Hole(2), Hole(1)),
        ])
        .unwrap();
        assert!(table.contains(&(Atom(Int), Hole(3))));
        assert!(table.contains(&(Hole(1), Hole(2))));
        assert!(table.contains(&(Hole(2), Hole(1))));
        assert!(table.iter().all(|(a, b)| a != b && *b != Any));
    }

    #[test]
    fn numeric_labels_are_private_and_exported_bounds_retain_numeric_atoms() {
        use crate::interval::Base::{Float, Rat};
        let bounds = vec![
            (Atom(Rat), Hole(0)),
            (Hole(0), Atom(Float)),
            (Field("".into(), Box::new(Atom(Int))), Hole(1)),
        ];
        let named = heads(&bounds);
        assert!(!named.contains_key(&0));
        assert_eq!(named[&1], HashSet::from([""]));
        let table = generalize(&bounds).unwrap();
        for edge in bounds {
            assert!(table.contains(&edge));
        }
    }

    #[test]
    fn heads_come_from_lower_bounds_without_picking_a_witness() {
        let tag = |key: &str| Field(key.into(), Box::new(Atom(Bool)));
        let bounds = vec![(tag("a"), Hole(0)), (Hole(0), Hole(1)), (Hole(1), tag("b"))];
        let graph = heads(&bounds);
        assert_eq!(graph[&1], HashSet::from(["a"]));
        assert!(generalize(&bounds).is_none());
    }
}
