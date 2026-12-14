//! §3.1. Resolve a scalar receiver after application, Fold and
//! accumulator edges are present. A cycle cannot supply its own tag.
use super::*;
use crate::method::demand::{Bounds, Demand, Requirements};

// Associated results must be introduced before their uses, including
// when delayed dot resolution discovered the producer last.
pub(super) fn ordered(mut roles: Vec<Requirement>) -> Option<Vec<Requirement>> {
    if roles.len() < 2 || !roles.iter().any(|d| d.output.is_some()) {
        return Some(roles);
    }
    let producer: HashMap<_, _> = roles
        .iter()
        .enumerate()
        .filter_map(|(i, d)| d.output.map(|(out, _)| (out, i)))
        .collect();
    let edges = roles
        .iter()
        .map(|d| {
            d.inputs
                .iter()
                .filter_map(|x| producer.get(x).copied())
                .collect()
        })
        .collect::<Vec<_>>();
    if edges.iter().all(Vec::is_empty) {
        return Some(roles);
    }
    let mut parts = partition(&edges, std::iter::empty());
    if parts.members.len() != roles.len() {
        return None;
    }
    for i in 0..roles.len() {
        while parts.index[i] != i {
            let j = parts.index[i];
            roles.swap(i, j);
            parts.index.swap(i, j);
        }
    }
    Some(roles)
}

impl Graph {
    // A literal can select the comparison domain immediately. A Fold
    // item (e.g. any xs) can supply the same evidence after shape closure.
    pub(in super::super) fn comparison(&mut self, a: Id, b: Id, equality: bool) -> Id {
        let lower = self.ports[a].lower.join(self.ports[b].lower);
        if self.comparison_bound(a, b, equality, lower).is_none() {
            self.comparisons.push((a, b, equality));
        }
        self.literal(Bound::scalar(Base::Bool))
    }

    fn comparison_bound(&mut self, a: Id, b: Id, equality: bool, lower: Bound) -> Option<()> {
        let numeric = Bound::scalar(Base::Float);
        let text = Bound::scalar(Base::Str);
        let domain = if lower != Bound::NEVER && lower.meet(numeric) == lower {
            numeric
        } else if equality && lower == text {
            text
        } else {
            return None;
        };
        self.require(a, domain);
        self.require(b, domain);
        Some(())
    }

    pub(in super::super) fn request(&mut self, carrier: Id, result: Id, op: Arithmetic) {
        self.operators.push((carrier, result, op));
    }

    pub(super) fn resolve_operators(&mut self) -> Option<bool> {
        if self.operators.is_empty() && self.comparisons.is_empty() {
            return Some(true);
        }
        // Collect lower evidence once per component. Never add the
        // precision floor of division as evidence for its own receiver.
        let mut edges = self
            .ports
            .iter_mut()
            .map(|p| std::mem::take(&mut p.before))
            .collect::<Vec<_>>();
        for &(carrier, out, op) in &self.operators {
            if op == Arithmetic::Div {
                edges[out].push(carrier);
            }
        }
        let scc = partition(&edges, std::iter::empty());
        let mut bounds = vec![Bound::default(); scc.members.len()];
        for (i, members) in scc.members.iter().enumerate() {
            let mut lower = Bound::default();
            for &j in members {
                lower = lower.join(self.ports[j].lower);
                for &k in &edges[j] {
                    lower = lower.join(bounds[scc.index[k]]);
                }
            }
            bounds[i] = lower;
        }
        for &(_, out, op) in &self.operators {
            if op == Arithmetic::Div {
                edges[out].pop();
            }
        }
        for (port, before) in self.ports.iter_mut().zip(edges) {
            port.before = before;
        }
        for (a, b, equality) in std::mem::take(&mut self.comparisons) {
            if !self.leaf(a) || !self.leaf(b) {
                return None;
            }
            let lower = bounds[scc.index[a]].join(bounds[scc.index[b]]);
            self.comparison_bound(a, b, equality, lower)?;
        }
        let numeric = Bound::scalar(Base::Float);
        let text = Bound::scalar(Base::Str);
        for (receiver, out, op) in std::mem::take(&mut self.operators) {
            let lower = bounds[scc.index[receiver]];
            // List append was discharged by shape alignment. The
            // standard catalog has no other arithmetic on lists.
            if op != Arithmetic::Add && self.lists.contains_key(&receiver) {
                return Some(false);
            }
            if !self.leaf(receiver) || !self.leaf(out) {
                return None;
            }
            if lower == Bound::default() {
                self.request(receiver, out, op);
                continue;
            }
            let domain = if lower.meet(numeric) == lower {
                if op == Arithmetic::Div {
                    let p = &mut self.ports[out];
                    p.before.push(receiver);
                    p.lower = p.lower.join(Bound::scalar(Base::Rat));
                }
                numeric
            } else if op == Arithmetic::Add && lower == text {
                text
            } else {
                return Some(false);
            };
            // Both operand flows already reach the result. Its upper
            // bound propagates backwards through the same cycle.
            self.require(out, domain);
        }
        if self.operators.len() > 1 {
            // Only paths carrying a variable witness sharing. The
            // temporary edges into unresolved Div outputs don't change
            // this test, since those outputs are seeds themselves.
            let mut live = vec![false; scc.members.len()];
            self.interface(
                self.members.iter().chain(&self.projections).copied(),
                |i, pos| {
                    if !pos && !self.ports[i].annotated {
                        live[scc.index[i]] = true;
                    }
                },
            );
            for &(_, _, item) in &self.elements {
                live[scc.index[item]] = true;
            }
            for &(_, out, op) in &self.operators {
                if op == Arithmetic::Div {
                    live[scc.index[out]] = true;
                }
            }
            for (i, members) in scc.members.iter().enumerate() {
                live[i] |= members
                    .iter()
                    .any(|&j| self.ports[j].before.iter().any(|&k| live[scc.index[k]]));
            }
            self.group_operators(|i| live[scc.index[i]]);
        }
        Some(true)
    }

    // §6.3. Share a dictionary only through variables, never because
    // the same literal occurs twice. Equate the carriers and associated
    // results, leaving the original operands independently observable.
    fn group_operators(&mut self, live: impl Fn(Id) -> bool) {
        // Joining two carriers can expose another shared input to a
        // downstream role. Every further round removes a demand.
        while self.operators.len() > 1 {
            let mut owners = HashMap::new();
            let mut work = Vec::new();
            let demands: Vec<_> = self
                .operators
                .iter()
                .map(|&(carrier, out, op)| {
                    let mut input = Bounds::at(2 * carrier as u64 + 1);
                    // Follow each edge at most once per role in this
                    // round. A shared upstream path is already covered
                    // by its first demand, even in a long chain of +.
                    work.push(carrier);
                    while let Some(i) = work.pop() {
                        if !live(i) {
                            continue;
                        }
                        let owner = owners.entry((op, i)).or_insert_with(|| {
                            work.extend_from_slice(&self.ports[i].before);
                            carrier
                        });
                        if *owner != carrier {
                            input.lower.push(2 * *owner as u64 + 1);
                        }
                    }
                    Demand {
                        role: op as u64,
                        inputs: vec![input],
                        outputs: (op == Arithmetic::Div)
                            .then(|| (0, Bounds::at(2 * out as u64)))
                            .into_iter()
                            .collect(),
                    }
                })
                .collect();
            let groups = Requirements::default().group(&demands);
            if groups.len() == demands.len() {
                return;
            }
            let old = std::mem::take(&mut self.operators);
            for group in groups {
                let (a, b, op) = old[group.origins[0]];
                for &n in &group.origins[1..] {
                    let (x, y, _) = old[n];
                    self.ports[a].before.push(x);
                    self.ports[x].before.push(a);
                    if op == Arithmetic::Div {
                        self.ports[b].before.push(y);
                        self.ports[y].before.push(b);
                    }
                }
                self.request(a, b, op);
            }
        }
    }
}
