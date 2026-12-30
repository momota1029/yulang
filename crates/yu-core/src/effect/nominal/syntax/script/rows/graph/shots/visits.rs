//! A visit whose action has been seen twice marks its gate repeated.
//! Freeze all groups at the same initial marks. Later marks do not
//! change reachability: zero stays zero and two is already saturated.
use super::{super::*, Shots};

#[derive(Default)]
pub(super) struct Waves {
    groups: Vec<Waiting>,
    ready: Vec<Id>,
    #[cfg(test)]
    counts: usize,
    #[cfg(test)]
    pulses: usize,
}

impl Waves {
    pub(super) fn solve(g: &Graph, shots: &Shots) -> PortSet {
        let mut waves = Self::default();
        waves.seed(g, shots);
        waves.close(g)
    }

    fn seed(&mut self, g: &Graph, shots: &Shots) {
        let mut groups = HashMap::<&[Key], Vec<(Id, Id)>>::new();
        for p in &shots.visits {
            if !g.repeated.contains(&p.gate) {
                groups
                    .entry(&p.plan.enter)
                    .or_default()
                    .push((p.action, p.gate));
            }
        }
        for (keys, sites) in groups {
            let counts = g.visit_counts(keys, &shots.aliases);
            #[cfg(test)]
            {
                self.counts += 1;
            }
            let mut actions = PortMap::<Successors>::default();
            for (action, gate) in sites {
                match counts.values[action] {
                    2 => self.ready.push(gate),
                    1 => actions.entry(action).or_default().push(gate),
                    _ => (),
                }
            }
            if !actions.is_empty() {
                self.groups.push(Waiting::new(actions, &counts.values));
            }
        }
    }

    fn close(&mut self, g: &Graph) -> PortSet {
        let mut added = PortSet::default();
        if self.ready.is_empty() {
            return added;
        }
        let next = g.count_edges();
        let mut pending = Vec::new();
        while let Some(gate) = self.ready.pop() {
            if !added.insert(gate) {
                continue;
            }
            for group in &mut self.groups {
                if !group.promote(gate) {
                    continue;
                }
                pending.push(gate);
                while let Some(row) = pending.pop() {
                    #[cfg(test)]
                    {
                        self.pulses += 1;
                    }
                    if let Some(gates) = group.actions.get(&row) {
                        self.ready.extend_from_slice(gates);
                    }
                    // Both sum and max send a second occurrence to a
                    // successor at one. A duplicate shot is not an edge.
                    for &to in &next[row] {
                        if !g.duplicate_shot(row, to) && group.promote(to) {
                            pending.push(to);
                        }
                    }
                }
            }
        }
        added
    }
}

// Keep one bit per row for a group with a pending action. A set bit
// means the first pulse already traversed every outgoing edge.
struct Waiting {
    actions: PortMap<Successors>,
    once: Vec<u64>,
}

impl Waiting {
    fn new(actions: PortMap<Successors>, values: &[u8]) -> Self {
        let mut once = vec![0; values.len().div_ceil(64)];
        for (i, &value) in values.iter().enumerate() {
            if value == 1 {
                once[i / 64] |= 1 << (i % 64);
            }
        }
        Self { actions, once }
    }

    fn promote(&mut self, i: Id) -> bool {
        let slot = &mut self.once[i / 64];
        let bit = 1 << (i % 64);
        let waiting = *slot & bit != 0;
        *slot &= !bit;
        waiting
    }
}

#[cfg(test)]
mod tests;
