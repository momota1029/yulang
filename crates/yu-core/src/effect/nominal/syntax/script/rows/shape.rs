//! Acyclic arrow skeletons. Unite only the shape of related ports.
//! Their scalar bounds and effect variables remain directional.
use super::graph::{Arrow, Id};
use std::collections::VecDeque;

pub(super) struct Classes {
    parent: Vec<Id>,
    shape: Vec<Option<Arrow>>,
}

impl Classes {
    pub fn new(shapes: impl Iterator<Item = Option<Arrow>>) -> Self {
        let shape: Vec<_> = shapes.collect();
        Self {
            parent: (0..shape.len()).collect(),
            shape,
        }
    }

    pub fn len(&self) -> usize {
        self.parent.len()
    }

    fn root(&mut self, mut i: Id) -> Id {
        while self.parent[i] != i {
            self.parent[i] = self.parent[self.parent[i]];
            i = self.parent[i];
        }
        i
    }

    pub fn arrow(&self, i: Id) -> Option<Arrow> {
        self.shape[self.parent[i]]
    }

    pub fn close(&mut self, mut work: VecDeque<(Id, Id)>) -> Option<()> {
        while let Some((x, y)) = work.pop_front() {
            let (x, y) = (self.root(x), self.root(y));
            if x == y {
                continue;
            }
            self.parent[y] = x;
            match (self.shape[x], self.shape[y]) {
                (Some(a), Some(b)) => {
                    work.push_back((a.input, b.input));
                    work.push_back((a.output, b.output));
                }
                (None, b) => self.shape[x] = b,
                _ => {}
            }
        }
        for i in 0..self.len() {
            self.parent[i] = self.root(i);
        }
        // Kahn's algorithm also handles shared function types without
        // walking all paths in their tree expansion.
        let mut degree = vec![0; self.len()];
        for i in 0..self.len() {
            if self.parent[i] == i
                && let Some(a) = self.shape[i]
            {
                degree[self.parent[a.input]] += 1;
                degree[self.parent[a.output]] += 1;
            }
        }
        let mut stack: Vec<_> = (0..self.len())
            .filter(|&i| self.parent[i] == i && degree[i] == 0)
            .collect();
        while let Some(i) = stack.pop() {
            if let Some(a) = self.shape[i] {
                for k in [a.input, a.output] {
                    let j = self.parent[k];
                    degree[j] -= 1;
                    if degree[j] == 0 {
                        stack.push(j);
                    }
                }
            }
        }
        degree.iter().all(|&n| n == 0).then_some(())
    }
}
