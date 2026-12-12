//! The two kinds of vertices are Pair.rows and Pair.expand. Iterate
//! lazily so the active stack stores one cursor per vertex, not all
//! remaining edges. A back edge precludes any finite descent height.

use super::{Closure, Id, Node, rigid};
use std::collections::{HashMap, hash_map::Entry};

pub(super) fn finite(nodes: &[Node], fixed: &[bool], graph: &Closure) -> bool {
    // Kernel.shallow. Every projected upper is a leaf.
    let flat = |i: Id| graph.upper[i].iter().all(|&u| !compound(nodes[u]));
    if nodes.iter().all(|&n| match n {
        Node::Field(_, a) => flat(a),
        Node::Arr(a, b) => flat(a) && flat(b),
        _ => true,
    }) {
        return true;
    }
    let depth = Depth {
        nodes,
        fixed,
        graph,
    };
    let mut marks = HashMap::new();
    let mut path = Vec::new();
    for (u, &node) in nodes.iter().enumerate() {
        if !compound(node) {
            continue;
        }
        // Kernel.depth_exact. Roots with atomic uppers are leaves.
        let roots = std::iter::once(Vertex::Task(None, u)).chain(
            graph.lower[u]
                .iter()
                .filter(|&&l| rigid(nodes[l]))
                .map(|&l| Vertex::Task(Some(l), u)),
        );
        for root in roots {
            if marks.contains_key(&root) {
                continue;
            }
            marks.insert(root, Mark::Active);
            path.push((root, depth.children(root)));
            while let Some((vertex, iter)) = path.last_mut() {
                let Some(child) = iter.next() else {
                    marks.insert(*vertex, Mark::Done);
                    path.pop();
                    continue;
                };
                match marks.entry(child) {
                    Entry::Occupied(e) if matches!(e.get(), Mark::Active) => return false,
                    Entry::Occupied(_) => {}
                    Entry::Vacant(e) => {
                        e.insert(Mark::Active);
                        path.push((child, depth.children(child)));
                    }
                }
            }
        }
    }
    true
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Vertex {
    Task(Option<Id>, Id),
    Row(Option<Id>, Id),
}

enum Mark {
    Active,
    Done,
}

struct Depth<'a> {
    nodes: &'a [Node],
    fixed: &'a [bool],
    graph: &'a Closure,
}

fn compound(n: Node) -> bool {
    matches!(n, Node::Field(..) | Node::Arr(..))
}

impl Depth<'_> {
    fn children(&self, vertex: Vertex) -> impl Iterator<Item = Vertex> + '_ {
        let mut projections = [None, None];
        let mut single = None;
        let mut lower = &[][..];
        let upper = match vertex {
            Vertex::Task(lo, u) => {
                projections = self.project(lo, u);
                u
            }
            Vertex::Row(key, u) => {
                single = Some(Vertex::Task(None, u));
                if let Some(k) = key {
                    lower = &self.graph.lower[k];
                }
                u
            }
        };
        projections
            .into_iter()
            .flatten()
            .flat_map(|(key, hi)| {
                self.graph.upper[hi]
                    .iter()
                    .filter(|&&u| compound(self.nodes[u]))
                    .map(move |&u| Vertex::Row(key, u))
            })
            .chain(single)
            .chain(
                lower
                    .iter()
                    .filter(|&&l| rigid(self.nodes[l]))
                    .map(move |&l| Vertex::Task(Some(l), upper)),
            )
    }

    fn project(&self, lo: Option<Id>, hi: Id) -> [Option<(Option<Id>, Id)>; 2] {
        // The joint closure has already aligned both rigid heads.
        let out = |l: Id| match self.nodes[l] {
            Node::Field(_, a) | Node::Arr(_, a) => a,
            _ => unreachable!("aligned compound lower bound"),
        };
        match self.nodes[hi] {
            Node::Field(k, a) => {
                let key = if self.fixed[k] { Some(a) } else { lo.map(out) };
                [Some((key, a)), None]
            }
            Node::Arr(d, r) => {
                // The domain reverses the comparison. With no lower
                // function it has no upper to follow.
                let domain = lo.map(|l| {
                    let Node::Arr(a, _) = self.nodes[l] else {
                        unreachable!("aligned arrow lower bound")
                    };
                    (Some(d), a)
                });
                [domain, Some((lo.map(out), r))]
            }
            _ => [None, None],
        }
    }
}
