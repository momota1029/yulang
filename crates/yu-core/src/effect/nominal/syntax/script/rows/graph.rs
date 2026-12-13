//! One constraint system per SCC. An application connects its argument
//! to the input port and reads the result and the latent row together.
//! Value flow reverses in arrow inputs. Row flow is covariant.
use super::*;
use std::collections::{HashSet, VecDeque};

pub(super) type Id = usize;

#[derive(Clone, Copy)]
pub(super) struct Arrow {
    pub input: Id,
    pub output: Id,
    pub latent: Id,
}

#[derive(Clone, Default)]
struct Port {
    arrow: Option<Arrow>,
    lower: Bound,
    upper: Option<Bound>,
    before: Vec<Id>,
}

#[derive(Clone, Default)]
pub(super) struct Graph {
    ports: Vec<Port>,
    value_roots: Vec<Id>,
    row_roots: Vec<Id>,
    rows: Vec<Vec<Id>>,
    operations: Vec<(Id, Operation)>,
    visible: HashMap<Id, Vec<Operation>>,
    handled: HashMap<Id, Vec<(u64, u64)>>,
    pending: VecDeque<(Id, Id)>,
}

impl Graph {
    pub fn port(&mut self) -> Id {
        let i = self.ports.len();
        self.ports.push(Port::default());
        i
    }

    pub fn literal(&mut self, x: Bound) -> Id {
        let i = self.port();
        self.ports[i].lower = x;
        i
    }

    pub fn require(&mut self, i: Id, b: Bound) {
        let p = &mut self.ports[i];
        p.upper = Some(p.upper.map_or(b, |a| a.meet(b)));
    }

    pub fn primitive_receiver(&self, i: Id) -> bool {
        let mut lower = Bound::default();
        visit(
            i,
            |k| &self.ports[k].before,
            |k| lower = lower.join(self.ports[k].lower),
        );
        lower != Bound::default() && !lower.0.contains(Base::Str)
    }

    pub fn row(&mut self) -> Id {
        let i = self.rows.len();
        self.rows.push(Vec::new());
        i
    }

    pub fn include(&mut self, from: Id, to: Id) {
        if from != to {
            self.rows[to].push(from);
        }
    }

    pub fn emit(&mut self, op: Operation, to: Id) {
        self.operations.push((to, op));
    }

    pub fn residual(&mut self, action: Id, handled: Vec<(u64, u64)>, to: Id) {
        let r = self.row();
        self.handled.insert(r, handled);
        self.include(action, r);
        self.include(r, to);
    }

    // A filtered edge applies only to visible local operations. An
    // unannotated callback variable is protected at the fresh boundary
    // (ScriptRows.forward). Never subtract a family from a whole tail.
    fn propagate(&mut self) {
        if self.operations.is_empty() {
            return;
        }
        let mut next = vec![Vec::new(); self.rows.len()];
        for (to, inputs) in self.rows.iter().enumerate() {
            for &from in inputs {
                next[from].push(to);
            }
        }
        let mut seen = HashSet::new();
        let mut todo = Vec::new();
        for (start, op) in &self.operations {
            todo.push(*start);
            while let Some(i) = todo.pop() {
                if !seen.insert((i, op.parent, op.op))
                    || self
                        .handled
                        .get(&i)
                        .is_some_and(|xs| xs.contains(&(op.parent, op.op)))
                {
                    continue;
                }
                self.visible.entry(i).or_default().push(op.clone());
                todo.extend_from_slice(&next[i]);
            }
        }
    }

    pub fn visible(&self, row: Id) -> &[Operation] {
        self.visible.get(&row).map_or(&[], Vec::as_slice)
    }

    pub fn arrow(&mut self, input: Id, output: Id, latent: Id) -> Id {
        let i = self.port();
        self.ports[i].arrow = Some(Arrow {
            input,
            output,
            latent,
        });
        i
    }

    pub fn callable(&mut self, i: Id) -> Arrow {
        if let Some(a) = self.ports[i].arrow {
            return a;
        }
        let a = Arrow {
            input: self.port(),
            output: self.port(),
            latent: self.row(),
        };
        self.ports[i].arrow = Some(a);
        a
    }

    pub fn flow(&mut self, from: Id, to: Id) {
        if from != to {
            self.pending.push_back((from, to));
        }
    }

    pub fn call(&mut self, f: Id, x: Id, now: Id) -> Id {
        let a = self.callable(f);
        self.flow(x, a.input);
        self.include(a.latent, now);
        a.output
    }

    // None denotes an unsupported skeleton. A scalar contradiction is
    // definitive only after the entire component has been elaborated.
    pub fn solve(&mut self) -> Option<bool> {
        // First close the *shape* equations. Do not unfold a recursive
        // arrow, and never equate its two endpoints' effect rows.
        let mut shapes = shape::Classes::new(self.ports.iter().map(|p| p.arrow));
        shapes.close(self.pending.clone())?;
        let mut class = (0..self.ports.len()).collect::<Vec<_>>();
        let mut seen = HashSet::new();
        while let Some((s, t)) = self.pending.pop_front() {
            if !seen.insert((s, t)) {
                continue;
            }
            if let Some(skeleton) = shapes.arrow(class[s]) {
                for v in [s, t] {
                    if self.ports[v].arrow.is_none() {
                        // A shared shape can expand exponentially. This is
                        // an optional finite-tree projection, like exports.
                        if class.len() > shapes.len() + super::TREE_LIMIT {
                            return None;
                        }
                        self.callable(v);
                        class.extend([skeleton.input, skeleton.output]);
                    }
                }
                let a = self.ports[s].arrow?;
                let b = self.ports[t].arrow?;
                self.flow(b.input, a.input);
                self.flow(a.output, b.output);
                self.include(a.latent, b.latent);
            } else {
                self.ports[t].before.push(s);
            }
        }
        // Reject concrete shape conflicts in this fragment. An arbitrary
        // unknown value still accepts any lower, including an arrow.
        for p in &self.ports {
            if p.arrow.is_some() && (p.lower != Bound::default() || p.upper.is_some()) {
                return None;
            }
        }
        let mut work: VecDeque<_> = self
            .ports
            .iter()
            .enumerate()
            .filter_map(|(i, p)| p.upper.map(|b| (i, b)))
            .collect();
        while let Some((i, b)) = work.pop_front() {
            for k in 0..self.ports[i].before.len() {
                let j = self.ports[i].before[k];
                let old = self.ports[j].upper;
                self.require(j, b);
                if self.ports[j].upper != old {
                    work.push_back((j, self.ports[j].upper?));
                }
            }
        }
        self.propagate();
        Some(
            self.ports
                .iter()
                .all(|p| p.upper.is_none_or(|u| p.lower.meet(u) == p.lower)),
        )
    }
}
mod project;

fn visit<'a>(start: Id, before: impl Fn(Id) -> &'a [Id], mut add: impl FnMut(Id)) {
    let mut seen = HashSet::new();
    let mut todo = vec![start];
    while let Some(i) = todo.pop() {
        if seen.insert(i) {
            add(i);
            todo.extend_from_slice(before(i));
        }
    }
}
