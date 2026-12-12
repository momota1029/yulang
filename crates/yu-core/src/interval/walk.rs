//! Construct a candidate from simultaneous rigid bounds. Domain
//! projection swaps upper and lower bounds. At an invariant label all
//! rigid upper bounds must denote the same type, even inside arrows.

use super::{Arena, Edge, Id, Node, closure::Closure};
use std::collections::{HashMap, HashSet};

pub(super) fn scan(
    nodes: &[Node],
    fixed: &[bool],
    edges: &Closure,
    values: &mut Arena,
) -> (Vec<Id>, Vec<Edge>) {
    let any = values.intern(Node::Any);
    let mut round = Round {
        nodes,
        fixed,
        edges,
        values,
        any,
        source_any: nodes.iter().position(|n| *n == Node::Any),
        spans: HashMap::new(),
        pending: HashSet::new(),
    };
    let mut assignment = vec![any; nodes.len()];
    // Non-hole walks contribute only invariant equations.
    let check_all = fixed.contains(&true);
    for (i, node) in nodes.iter().enumerate() {
        if check_all || matches!(node, Node::Hole(_)) {
            assignment[i] = round.build(round.root(i));
        }
    }
    (assignment, round.pending.into_iter().collect())
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct Span {
    lo: Vec<Id>,
    hi: Vec<Id>,
}

struct Round<'a> {
    nodes: &'a [Node],
    fixed: &'a [bool],
    edges: &'a Closure,
    values: &'a mut Arena,
    any: Id,
    source_any: Option<Id>,
    // None is reserved for a state on the current descent path.
    spans: HashMap<Span, Option<Id>>,
    pending: HashSet<Edge>,
}

enum Task {
    Visit(Span),
    Finish { span: Span, cuts: usize },
}

impl Round<'_> {
    fn build(&mut self, root: Span) -> Id {
        let mut tasks = vec![Task::Visit(root)];
        let mut output = Vec::new();
        let mut cuts = 0;
        while let Some(task) = tasks.pop() {
            match task {
                Task::Visit(span) => {
                    if let Some(state) = self.spans.get(&span) {
                        if state.is_none() {
                            cuts += 1;
                        }
                        output.push(state.unwrap_or(self.any));
                        continue;
                    }
                    let Some((&first, others)) = span.hi.split_first() else {
                        output.push(self.any);
                        continue;
                    };
                    match self.nodes[first] {
                        Node::Atom(b) => output.push(self.values.intern(Node::Atom(b))),
                        Node::Field(label, arg) => {
                            let child = if self.fixed[label] {
                                for &other in others {
                                    self.pending.insert((first, other));
                                    self.pending.insert((other, first));
                                }
                                self.root(arg)
                            } else {
                                self.step(&span, false)
                            };
                            self.spans.insert(span.clone(), None);
                            tasks.push(Task::Finish { span, cuts });
                            tasks.push(Task::Visit(child));
                        }
                        Node::Arr(..) => {
                            let domain = self.step(&span, true);
                            let result = self.step(&span, false);
                            self.spans.insert(span.clone(), None);
                            tasks.push(Task::Finish { span, cuts });
                            tasks.push(Task::Visit(result));
                            tasks.push(Task::Visit(domain));
                        }
                        _ => unreachable!("span contains rigid bounds only"),
                    }
                }
                Task::Finish { span, cuts: before } => {
                    let value = match self.nodes[span.hi[0]] {
                        Node::Field(k, _) => Node::Field(k, output.pop().unwrap()),
                        Node::Arr(..) => {
                            let b = output.pop().unwrap();
                            Node::Arr(output.pop().unwrap(), b)
                        }
                        _ => unreachable!("only composite heads have continuations"),
                    };
                    let i = self.values.intern(value);
                    // An active-path cut gives Any locally. Its ancestors
                    // may have a different value when entered from elsewhere.
                    if before == cuts {
                        self.spans.insert(span, Some(i));
                    } else {
                        self.spans.remove(&span);
                    }
                    output.push(i);
                }
            }
        }
        output.pop().unwrap()
    }

    fn root(&self, i: Id) -> Span {
        Span {
            lo: self.rigid(self.edges.lower[i].iter().copied()),
            hi: self.rigid(self.edges.upper[i].iter().copied()),
        }
    }

    fn step(&self, span: &Span, domain: bool) -> Span {
        let (lo, hi) = if domain {
            (&span.hi, &span.lo)
        } else {
            (&span.lo, &span.hi)
        };
        let child = |&i: &Id| match self.nodes[i] {
            Node::Arr(a, b) => Some(if domain { a } else { b }),
            Node::Field(_, x) if !domain => Some(x),
            _ => self.source_any,
        };
        Span {
            lo: self.rigid(
                lo.iter()
                    .filter_map(child)
                    .flat_map(|i| self.edges.lower[i].iter().copied()),
            ),
            hi: self.rigid(
                hi.iter()
                    .filter_map(child)
                    .flat_map(|i| self.edges.upper[i].iter().copied()),
            ),
        }
    }

    fn rigid(&self, ids: impl Iterator<Item = Id>) -> Vec<Id> {
        let mut v: Vec<_> = ids
            .filter(|&i| !matches!(self.nodes[i], Node::Hole(_) | Node::Any))
            .collect();
        v.sort_unstable();
        v.dedup();
        v
    }
}
