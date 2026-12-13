//! Inverted index of request inputs. A new equality brings two
//! disjoint posting lists together. Only compare hits across that cut.
use super::Sets;
use std::collections::{HashMap, hash_map::Entry};

#[derive(Default)]
pub(super) struct Variables {
    ids: HashMap<u64, usize>,
    nodes: Vec<Node>,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) struct Position {
    pub role: u64,
    pub arity: usize,
    pub k: usize,
}

struct Node {
    parent: usize,
    weight: usize,
    users: HashMap<Position, Vec<usize>>,
}

impl Variables {
    fn index(&mut self, v: u64) -> usize {
        *self.ids.entry(v).or_insert_with(|| {
            let parent = self.nodes.len();
            self.nodes.push(Node {
                parent,
                weight: 1,
                users: HashMap::new(),
            });
            parent
        })
    }

    fn root(&mut self, v: u64) -> usize {
        let mut x = self.index(v);
        while self.nodes[x].parent != x {
            let p = self.nodes[x].parent;
            self.nodes[x].parent = self.nodes[p].parent;
            x = self.nodes[x].parent;
        }
        x
    }

    // Register all occurrences before the first union. A unary hit
    // already forces a join, so a single representative is enough.
    pub(super) fn post(&mut self, v: u64, pos: Position, i: usize, sets: &mut Sets) {
        let id = self.index(v);
        let node = &mut self.nodes[id];
        let list = node.users.entry(pos).or_default();
        if list.last() == Some(&i) {
            return;
        }
        for &j in list.iter() {
            sets.hit(i, j, pos);
        }
        if pos.arity > 1 || list.is_empty() {
            list.push(i);
            node.weight += 1;
        }
    }

    pub(super) fn equate(&mut self, x: u64, y: u64, sets: &mut Sets) {
        if x == y {
            return;
        }
        let (mut a, mut b) = (self.root(x), self.root(y));
        if a == b {
            return;
        }
        // Each moved posting is now in a class at least twice as heavy.
        if self.nodes[a].weight < self.nodes[b].weight {
            std::mem::swap(&mut a, &mut b);
        }
        self.nodes[b].parent = a;
        self.nodes[a].weight += self.nodes[b].weight;
        for (pos, moved) in std::mem::take(&mut self.nodes[b].users) {
            match self.nodes[a].users.entry(pos) {
                Entry::Vacant(e) => {
                    e.insert(moved);
                }
                Entry::Occupied(mut e) => {
                    for &i in &moved {
                        for &j in e.get() {
                            sets.hit(i, j, pos);
                        }
                    }
                    if pos.arity > 1 {
                        e.get_mut().extend(moved);
                    }
                }
            }
        }
    }
}
