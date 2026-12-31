//! DivisionWave. A division may feed a role key in the same component.
//! Resolve only numeric carriers whose entire predecessor cone is known.
//! Unresolved, cyclic and structural inputs stay with the ordinary solver.
use super::*;
use std::collections::hash_map::Entry;

#[derive(Default)]
struct Gate {
    subscribed: bool,
    missing: usize,
    positive: bool,
    users: Vec<Id>,
}

/// Subscribe to each dependency at most once. A role output first
/// becomes inspectable in the wave *after* its dictionary was selected.
#[derive(Default)]
pub(super) struct Plan {
    gates: HashMap<Id, Gate>,
    work: Vec<Id>,
    outputs: HashMap<Id, Vec<Id>>,
    remaining: HashMap<Id, usize>,
    committed: bool,
}

impl Plan {
    pub(super) fn new(g: &Graph) -> Self {
        let mut plan = Self::default();
        if !g.elements.is_empty() {
            for &(carrier, out, op) in &g.operators {
                if op == Arithmetic::Div {
                    plan.outputs.entry(carrier).or_default().push(out);
                    *plan.remaining.entry(out).or_default() += 1;
                    if let Entry::Vacant(slot) = plan.gates.entry(carrier) {
                        slot.insert(Gate::default());
                        plan.work.push(carrier);
                    }
                }
            }
        }
        plan
    }

    pub(super) fn wake(&mut self, port: Id) {
        if self.gates.get(&port).is_some_and(|gate| !gate.subscribed) {
            self.work.push(port);
        }
    }

    fn subscribe(&mut self, g: &Graph, i: Id, open: &HashSet<Id>) {
        let p = &g.ports[i];
        let numeric = Bound::scalar(Base::Float);
        if p.dividing()
            || (open.contains(&i) && !p.annotated())
            || !g.leaf(i)
            || g.product_bounds.contains_key(&i)
            || g.rigid_source(i)
            || p.lower.join(numeric) != numeric
        {
            return;
        }
        let mut missing = 0;
        let mut positive = p.lower != Bound::NEVER;
        for &source in &g.before[i] {
            let gate = self.gates.entry(source).or_insert_with(|| {
                self.work.push(source);
                Gate::default()
            });
            if gate.subscribed && gate.missing == 0 {
                positive |= gate.positive;
            } else {
                gate.users.push(i);
                missing += 1;
            }
        }
        let gate = self.gates.get_mut(&i).unwrap();
        gate.subscribed = true;
        gate.missing = missing;
        gate.positive = positive;
    }

    pub(super) fn advance(&mut self, g: &mut Graph, open: &HashSet<Id>) {
        while let Some(i) = self.work.pop() {
            if !self.gates[&i].subscribed {
                self.subscribe(g, i, open);
            }
            let ready = self.gates.get_mut(&i).unwrap();
            if !ready.subscribed || ready.missing != 0 {
                continue;
            }
            let positive = ready.positive;
            for target in std::mem::take(&mut ready.users) {
                let next = self.gates.get_mut(&target).unwrap();
                next.missing -= 1;
                next.positive |= positive;
                if next.missing == 0 {
                    self.work.push(target);
                }
            }
            if positive
                && self
                    .outputs
                    .get(&i)
                    .is_some_and(|ids| ids.iter().all(|&out| g.leaf(out)))
            {
                let outputs = self.outputs.remove(&i).unwrap();
                self.committed = true;
                for out in outputs {
                    g.numeric_division(i, out);
                    g.require(out, Bound::scalar(Base::Float));
                    let left = self.remaining.get_mut(&out).unwrap();
                    *left -= 1;
                    if *left == 0 {
                        g.ports[out].set_dividing(false);
                        self.wake(out);
                    }
                }
            }
        }
    }

    pub(super) fn finish(self, g: &mut Graph) {
        if self.committed {
            g.operators.retain(|&(carrier, _, op)| {
                op != Arithmetic::Div || self.outputs.contains_key(&carrier)
            });
        }
    }
}

impl Graph {
    pub(super) fn numeric_division(&mut self, carrier: Id, out: Id) {
        let p = &mut self.ports[out];
        self.before.push(out, carrier);
        p.lower = p.lower.join(Bound::scalar(Base::Rat));
    }
}
