//! OutputShare.reuse_exact. Each completed component summarizes its
//! entire predecessor cone in one immutable selection wave.
use super::*;
use std::cell::RefCell;

#[derive(Default)]
pub(in super::super) struct Reads {
    pub(super) open: HashSet<Id>,
    table: RefCell<Cones<Summary>>,
}

impl Reads {
    pub(in super::super) fn new(open: HashSet<Id>) -> Self {
        Self {
            open,
            ..Self::default()
        }
    }

    pub(super) fn get(&self, graph: &Graph, input: Id) -> Summary {
        let local = |i: Id| {
            let port = &graph.ports[i];
            let mut reading = outputs::Reading::default();
            reading.push(
                port.lower,
                graph.assumed.alternatives.get(i).copied().flatten(),
            );
            Summary {
                reading,
                waiting: port.waiting(self.open.contains(&i)),
                rigid: if graph.rigid_source(i) {
                    Rigid::One(i)
                } else {
                    Rigid::None
                },
                blocks_given: graph.has_assumptions()
                    && (port.lower != Bound::NEVER || !graph.leaf(i)),
            }
        };
        // Literal keys need no table, even when used in isolation.
        if graph.ports[input].before.is_empty() {
            return local(input);
        }
        self.table
            .borrow_mut()
            .read(input, |i| &graph.ports[i].before, local, Summary::merge)
    }
}

#[derive(Clone, Copy, Default)]
pub(super) enum Rigid {
    #[default]
    None,
    One(Id),
    Many,
}

#[derive(Clone, Copy, Default)]
pub(super) struct Summary {
    pub(super) reading: outputs::Reading,
    pub(super) waiting: bool,
    pub(super) rigid: Rigid,
    pub(super) blocks_given: bool,
}

impl Summary {
    fn merge(&mut self, other: Self) {
        self.reading.merge(other.reading);
        self.waiting |= other.waiting;
        self.blocks_given |= other.blocks_given;
        self.rigid = match (self.rigid, other.rigid) {
            (Rigid::None, r) | (r, Rigid::None) => r,
            (Rigid::One(i), Rigid::One(j)) if i == j => Rigid::One(i),
            _ => Rigid::Many,
        };
    }
}

#[cfg(test)]
mod tests;
