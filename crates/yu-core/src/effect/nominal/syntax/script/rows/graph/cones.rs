//! Predecessor summaries for a fixed graph, fixed local contributions
//! and an associative, commutative, idempotent merge (up to observation).
//! Reuse across roots, never across changes to any of those inputs.
use super::{Id, PortMap};

#[derive(Default)]
pub(super) struct Cones<T> {
    states: PortMap<State<T>>,
    active: Vec<Id>,
    frames: Vec<Frame<T>>,
    #[cfg(test)]
    pub(super) edges: usize,
}

enum State<T> {
    Active(usize),
    Done(T),
}

struct Frame<T> {
    slot: usize,
    low: usize,
    next: usize,
    summary: T,
}

impl<T: Copy> Cones<T> {
    pub(super) fn contains(&self, id: Id) -> bool {
        self.states.contains_key(&id)
    }

    fn enter(&mut self, i: Id, summary: T) {
        let slot = self.active.len();
        self.states.insert(i, State::Active(slot));
        self.active.push(i);
        self.frames.push(Frame {
            slot,
            low: slot,
            next: 0,
            summary,
        });
    }

    // Iterative Tarjan on just the missing predecessors. Stack slots
    // serve as discovery numbers while active. A completed suffix
    // cannot be part of any later cycle, so its slots can be reused.
    pub(super) fn read<'a>(
        &mut self,
        input: Id,
        before: impl Fn(Id) -> &'a [Id],
        mut local: impl FnMut(Id) -> T,
        mut merge: impl FnMut(&mut T, T),
    ) -> T {
        if let Some(State::Done(summary)) = self.states.get(&input) {
            return *summary;
        }
        self.enter(input, local(input));
        loop {
            let frame = self.frames.last_mut().unwrap();
            let parents = before(self.active[frame.slot]);
            if let Some(&i) = parents.get(frame.next) {
                frame.next += 1;
                #[cfg(test)]
                {
                    self.edges += 1;
                }
                match self.states.get(&i) {
                    Some(State::Done(summary)) => merge(&mut frame.summary, *summary),
                    Some(State::Active(slot)) => frame.low = frame.low.min(*slot),
                    None => self.enter(i, local(i)),
                }
                continue;
            }

            // The tree fold includes every member's local contribution
            // and all exits to completed components. Edges within this
            // component require no additional copies of those facts.
            let frame = self.frames.pop().unwrap();
            if frame.low == frame.slot {
                for i in self.active.drain(frame.slot..) {
                    self.states.insert(i, State::Done(frame.summary));
                }
            }
            let Some(parent) = self.frames.last_mut() else {
                return frame.summary;
            };
            parent.low = parent.low.min(frame.low);
            merge(&mut parent.summary, frame.summary);
        }
    }
}
