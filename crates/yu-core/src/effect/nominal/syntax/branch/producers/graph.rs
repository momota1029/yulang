//! Determine which functions can expose a request before selecting any
//! handler. A non-tail edge inside such an SCC would require arbitrarily
//! many saved frames. Tail.Package.termination proves this criterion for
//! reachable calls with fixed frames (lean/Fresh/UnionFrameBound.lean).
use super::{Cause, Diagnostic, Draft, Node, Pending, Source, Value, error};
use crate::{
    effect::Mark,
    recursive::{branch::Op, graph::partition},
};

pub(super) struct Graph {
    component: Vec<usize>,
    first: Vec<Option<Mark>>,
}

impl Graph {
    pub fn new(source: &[Source], first_function: usize) -> Self {
        let mut edges = vec![vec![]; source.len()];
        let mut first = vec![None; source.len()];
        for (i, f) in source.iter().enumerate().skip(first_function) {
            collect(&f.body, &mut edges[i], &mut first[i]);
        }
        let parts = partition(&edges, std::iter::empty());
        let mut visible = Vec::with_capacity(parts.members.len());
        for (id, group) in parts.members.iter().enumerate() {
            let mut mark = None;
            for &i in group {
                if let Some(m) = first[i].as_ref() {
                    include(&mut mark, m);
                }
                for &j in &edges[i] {
                    let dest = parts.index[j];
                    if dest != id
                        && let Some(m) = &visible[dest]
                    {
                        include(&mut mark, m);
                    }
                }
            }
            visible.push(mark);
        }
        Self {
            component: parts.index,
            first: visible,
        }
    }

    pub fn open(&self, i: usize) -> bool {
        self.first[self.component[i]].is_some()
    }

    pub fn recursive(&self, i: usize, j: usize) -> bool {
        self.component[i] == self.component[j]
    }

    pub fn pending(&self, x: &Draft) -> bool {
        match x {
            Draft::Call(i, _) => self.open(*i),
            Draft::Action(p) => match p.as_ref() {
                Pending::Local(a, _) => !a.summary().row.is_empty(),
                Pending::Sequence { .. } => true,
                Pending::Consumer { .. } => false,
            },
            Draft::Select(rows, fallback) => {
                rows.iter().any(|(t, b)| self.pending(t) || self.pending(b))
                    || self.pending(fallback)
            }
            Draft::Branch(c, a, b) => self.pending(c) || self.pending(a) || self.pending(b),
            _ => zero_test(x).is_some_and(|y| self.pending(y)),
        }
    }

    pub fn unhandled(&self, i: usize, site: &Node) -> Diagnostic {
        let m = self.first[self.component[i]]
            .as_ref()
            .expect("open producer");
        error(site, Cause::Unhandled(m.clone()))
    }
}

pub(super) fn zero_test(x: &Draft) -> Option<&Draft> {
    let Draft::Binary(Op::Eq, a, b) = x else {
        return None;
    };
    let zero = |e: &Draft| matches!(e,Draft::Literal(Value::Num(v)) if v == &0.into());
    if zero(b) {
        Some(a)
    } else if zero(a) {
        Some(b)
    } else {
        None
    }
}

fn include(first: &mut Option<Mark>, m: &Mark) {
    if first
        .as_ref()
        .is_none_or(|old| (m.parent, m.op) < (old.parent, old.op))
    {
        *first = Some(m.clone());
    }
}

fn collect(x: &Draft, calls: &mut Vec<usize>, first: &mut Option<Mark>) {
    match x {
        Draft::Call(i, _) => calls.push(*i),
        Draft::Select(rows, fallback) => {
            for (t, b) in rows {
                collect(t, calls, first);
                collect(b, calls, first);
            }
            collect(fallback, calls, first);
        }
        Draft::Branch(c, a, b) => {
            collect(c, calls, first);
            collect(a, calls, first);
            collect(b, calls, first);
        }
        Draft::Action(p) => match p.as_ref() {
            Pending::Local(a, _) => {
                for m in &a.summary().row {
                    include(first, m);
                }
            }
            Pending::Sequence { first: start, rest } => {
                collect(start, calls, first);
                for (m, _) in rest {
                    include(first, m);
                }
            }
            Pending::Consumer { .. } => {}
        },
        _ => {
            if let Some(test) = zero_test(x) {
                collect(test, calls, first);
            }
        }
    }
}
