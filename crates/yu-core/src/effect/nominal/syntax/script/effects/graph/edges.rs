//! The instruction range is fixed before linking nested handlers. A PC
//! usually has one successor. Keep that target in its own slot and grow
//! only the rows for branches and the separate synthetic vertices.
use super::{FxHashMap, Successors};
use crate::recursive::graph::edges::{Edges as Row, Lists};
use std::ops::Index;

#[derive(Default)]
pub(super) struct Edges {
    slots: Vec<Row>,
    branches: Lists,
    extra: Vec<Successors>,
}

impl Edges {
    pub(super) fn new(count: usize) -> Self {
        Self {
            slots: std::iter::repeat_with(Row::new).take(count).collect(),
            ..Self::default()
        }
    }

    // A published suffix already has rows, with no instruction range.
    pub(super) fn rows(extra: Vec<Successors>) -> Self {
        Self {
            extra,
            ..Self::default()
        }
    }

    pub(super) fn len(&self) -> usize {
        self.slots.len() + self.extra.len()
    }

    pub(super) fn vertex(&mut self) -> usize {
        let id = self.len();
        self.extra.push(Successors::new());
        id
    }

    #[inline]
    pub(super) fn push(&mut self, from: usize, to: usize) {
        if let Some(row) = self.slots.get_mut(from) {
            row.push(&mut self.branches, to);
        } else {
            self.extra[from - self.slots.len()].push(to);
        }
    }

    // Rewrite only the edges already present. Adding the fall-through
    // from an entrance before this pass would redirect it to itself.
    pub(super) fn redirect(&mut self, entries: &FxHashMap<usize, usize>) {
        let redirect = |row: &mut [usize]| {
            for edge in row {
                if let Some(&entry) = entries.get(edge) {
                    *edge = entry;
                }
            }
        };
        for slot in &mut self.slots {
            redirect(slot.slice_mut(&mut self.branches));
        }
        for row in &mut self.extra {
            redirect(row);
        }
    }
}

impl Index<usize> for Edges {
    type Output = [usize];

    fn index(&self, from: usize) -> &[usize] {
        if let Some(row) = self.slots.get(from) {
            row.slice(&self.branches)
        } else {
            &self.extra[from - self.slots.len()]
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn entrances_redirect_existing_edges_once_and_preserve_repeated_targets() {
        let mut edges = Edges::new(5);
        let gate = edges.vertex();
        let ret = edges.vertex();
        assert_eq!((gate, ret), (5, 6));
        for (src, dst) in [
            (0, 1),
            (1, 1),
            (1, 2),
            (1, 1),
            (2, 3),
            (2, 1),
            (3, ret),
            (ret, 1),
        ] {
            edges.push(src, dst);
        }
        edges.redirect(&[(1, gate)].into_iter().collect());
        edges.push(gate, 1);
        assert_eq!(&edges[0], &[gate]);
        assert_eq!(&edges[1], &[gate, 2, gate]);
        assert_eq!(&edges[2], &[3, gate]);
        assert_eq!(&edges[3], &[ret]);
        assert!(edges[4].is_empty());
        assert_eq!(&edges[gate], &[1]);
        assert_eq!(&edges[ret], &[gate]);
    }

    #[test]
    fn reuse_requires_both_directions_and_one_covering_start() {
        let mut edges = Edges::new(4);
        for (from, to) in [(0, 1), (1, 0), (1, 2), (3, 0)] {
            edges.push(from, to);
        }
        let mut queries = super::super::Residuals::new(super::super::Graph {
            owner: 0,
            end: 4,
            edges,
            gates: Default::default(),
            suspended: Default::default(),
        });
        queries.visit(&[2, 0, 0]);
        assert_eq!(queries.root, Some(0));
        queries.visit(&[1]);
        assert_eq!(queries.root, Some(0)); // Kept the old traversal.
        queries.visit(&[2]);
        assert_eq!(queries.live, [false, false, true, false]); // No return path.
        queries.visit(&[3, 2]);
        assert_eq!(queries.live, [true; 4]); // An outside start reaches the old root.
        assert_eq!(queries.root, None); // The first tree did not cover both starts.
    }

    #[test]
    fn reach_matches_transitive_closure_with_cycles_and_multiple_starts() {
        for mask in 0u16..512 {
            let mut paths: [u16; 3] = std::array::from_fn(|i| (mask >> (3 * i)) & 7);
            let mut edges = Edges::new(3);
            for (i, row) in paths.iter_mut().enumerate() {
                for j in 0..3 {
                    if *row & (1 << j) != 0 {
                        edges.push(i, j);
                    }
                }
                *row |= 1 << i;
            }
            for k in 0..3 {
                for i in 0..3 {
                    if paths[i] & (1 << k) != 0 {
                        paths[i] |= paths[k];
                    }
                }
            }
            let graph = super::super::Graph {
                owner: 0,
                end: 3,
                edges,
                gates: Default::default(),
                suspended: Default::default(),
            };
            let mut queries = super::super::Residuals::new(graph);
            let vertices = |set: u16| (0..3).filter(move |i| set & (1 << i) != 0);
            for seeds in 0..8 {
                let starts = vertices(seeds);
                let expected = starts.clone().fold(0, |union, i| union | paths[i]);
                let starts: Vec<_> = starts.collect();
                let live = queries.graph.reach(starts.clone());
                for previous in 0..8 {
                    queries.visit(&vertices(previous).collect::<Vec<_>>());
                    queries.visit(&starts);
                    assert_eq!(
                        queries.live, live,
                        "edges {mask}, previous {previous}, starts {seeds}"
                    );
                }
                for (i, seen) in live.into_iter().enumerate() {
                    assert_eq!(
                        seen,
                        expected & (1 << i) != 0,
                        "edges {mask}, starts {seeds}"
                    );
                }
            }
        }
    }
}
