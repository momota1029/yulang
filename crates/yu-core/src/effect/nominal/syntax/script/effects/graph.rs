//! Control-flow overapproximation for resumptions. A nested wrapped
//! call can run the action suffix, value arms and operation arms again.
//! Keep return addresses separate from the normal fall-through edge.
use super::*;
mod origin;
pub(super) use origin::Origin;
mod order;
pub(super) use order::Before;
use std::collections::HashSet;

#[derive(Default)]
pub(super) struct Routes {
    // Both tables use (instruction address, operation).
    pub wraps: Vec<(usize, usize)>,
    intercepted: Vec<(usize, usize)>,
}

impl Routes {
    pub fn capture(&mut self, owner: usize, action: &[Occurrence], clauses: &[Clause]) {
        let ops: HashSet<_> = clauses.iter().map(|c| c.operation).collect();
        for q in action {
            if ops.contains(&q.operation) && !q.hidden.contains(&owner) {
                self.intercepted.push((q.pc, q.operation));
            }
        }
    }
}

pub(super) struct Graph {
    owner: usize,
    end: usize,
    edges: Vec<Vec<usize>>,
}

impl Graph {
    pub fn action(
        owner: usize,
        steps: &[Step],
        action: &mut [Occurrence],
        routes: &HashMap<usize, Routes>,
    ) -> Self {
        if action.is_empty() {
            return Self {
                owner,
                end: steps.len(),
                edges: Vec::new(),
            };
        }
        action.sort_by_key(|q| q.pc);
        Self::build(owner, steps, routes)
    }

    fn reach(&self, mut todo: Vec<usize>) -> Vec<bool> {
        let mut live = vec![false; self.edges.len()];
        while let Some(i) = todo.pop() {
            if !std::mem::replace(&mut live[i], true) {
                todo.extend(&self.edges[i]);
            }
        }
        live
    }

    pub(super) fn build(owner: usize, steps: &[Step], routes: &HashMap<usize, Routes>) -> Self {
        let mut g = Self {
            owner,
            end: steps.len(),
            edges: vec![Vec::new(); steps.len() - owner],
        };
        let mut returns = HashMap::new();
        for (pc, step) in steps.iter().enumerate().skip(owner + 1) {
            match step {
                Step::Jump(dst) => {
                    g.edge(pc, *dst);
                    continue;
                }
                Step::Unless { target, .. } => g.edge(pc, *target),
                // A junction retries strictly after the offer.
                Step::Offer { end, .. } if *end < steps.len() => {
                    g.edge(*end, pc + 1);
                }
                Step::Handler(op) => match op.as_ref() {
                    Control::Procedure(h) => {
                        g.edge(pc, h.after);
                        continue;
                    }
                    Control::Enter(h) => {
                        if let Some(nested) = routes.get(&pc) {
                            returns.insert(pc, g.link(nested, h));
                        }
                    }
                    Control::Finish { owner: id, .. } => {
                        if let Some(&ret) = returns.get(id) {
                            g.edges[pc - owner].push(ret);
                            continue;
                        }
                        // A transparent function boundary has just
                        // one normal exit, with no handler routes.
                    }
                    _ => (),
                },
                _ => (),
            }
            g.edge(pc, pc + 1);
        }
        g
    }

    fn edge(&mut self, from: usize, to: usize) {
        if self.owner < to && to < self.end {
            self.edges[from - self.owner].push(to - self.owner);
        }
    }

    fn vertex(&mut self) -> usize {
        let i = self.edges.len();
        self.edges.push(Vec::new());
        i
    }

    // Factor fan-out through one vertex per (owner, operation, direction),
    // and one common return vertex. Avoid a product of sites and arms.
    fn link(&mut self, routes: &Routes, h: &Code) -> usize {
        let mut hubs = HashMap::new();
        for arm in &h.clauses {
            let (handle, _) = *hubs
                .entry(arm.operation)
                .or_insert_with(|| (self.vertex(), self.vertex()));
            self.edges[handle].push(arm.entry - self.owner);
        }
        for &(send, op) in &routes.intercepted {
            let (handle, resume) = hubs[&op];
            self.edges[send - self.owner].push(handle);
            self.edges[resume].push(send + 1 - self.owner);
        }
        let ret = self.vertex();
        if h.after < self.end {
            self.edges[ret].push(h.after - self.owner);
        }
        for &(call, op) in &routes.wraps {
            let (_, resume) = hubs[&op];
            self.edges[call - self.owner].push(resume);
            self.edges[ret].push(call + 1 - self.owner);
        }
        ret
    }

    // ScriptSuffix.exact. Start strictly after each intercepted request.
    // Share this traversal across all arms of a given operation.
    pub fn residual(self: &Rc<Self>, action: &[Occurrence], id: usize) -> Rc<[Occurrence]> {
        let mut todo = Vec::new();
        let mut intercepted = HashSet::new();
        for q in action {
            if q.operation == id && !q.hidden.contains(&self.owner) && intercepted.insert(q.pc) {
                let next = q.pc + 1;
                if next < self.end {
                    todo.push(next - self.owner);
                }
            }
        }
        if intercepted.is_empty() {
            return Rc::from([]);
        }
        let live = self.reach(todo);
        let within =
            Origin::following(action, id, Some(self.owner), |pc| intercepted.contains(&pc));
        action
            .iter()
            .enumerate()
            .filter(|(i, q)| live[q.pc - self.owner] || within[*i])
            .map(|(_, q)| Occurrence {
                origin: Some(Rc::new(Origin::save(self, q))),
                ..q.clone()
            })
            .collect()
    }
}
