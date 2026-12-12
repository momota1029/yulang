//! Construct a candidate from simultaneous rigid bounds. Domain
//! projection swaps upper and lower bounds. At an invariant label all
//! rigid upper bounds must denote the same type, even inside arrows.

mod rows;

use super::{Arena, Edge, Id, Node, closure::Closure};
use rows::{Projection, single};
use std::collections::{HashMap, HashSet};

pub(super) fn scan(
    nodes: &[Node],
    fixed: &[bool],
    edges: &Closure,
    values: &mut Arena,
) -> Option<(Vec<Id>, Vec<Edge>)> {
    let mut round = Round::new(nodes, fixed, edges, values);
    let mut assignment = vec![round.any; nodes.len()];
    // Non-hole walks contribute only invariant equations.
    let check_all = fixed.contains(&true);
    for (i, node) in nodes.iter().enumerate() {
        if check_all || matches!(node, Node::Hole(_)) {
            assignment[i] = round.build(round.root(i))?;
        }
    }
    Some((assignment, round.pending.into_iter().collect()))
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
    projection: Projection,
    #[cfg(test)]
    visits: usize,
}

enum Task {
    Visit(Span),
    Finish(Span),
}

impl<'a> Round<'a> {
    fn new(
        nodes: &'a [Node],
        fixed: &'a [bool],
        edges: &'a Closure,
        values: &'a mut Arena,
    ) -> Self {
        Self {
            nodes,
            fixed,
            edges,
            any: values.intern(Node::Any),
            values,
            source_any: nodes.iter().position(|n| *n == Node::Any),
            spans: HashMap::new(),
            pending: HashSet::new(),
            projection: Projection::default(),
            #[cfg(test)]
            visits: 0,
        }
    }

    fn build(&mut self, root: Span) -> Option<Id> {
        let mut tasks = vec![Task::Visit(root)];
        let mut output = Vec::new();
        while let Some(task) = tasks.pop() {
            match task {
                Task::Visit(span) => {
                    #[cfg(test)]
                    {
                        self.visits += 1;
                    }
                    if let Some(state) = self.spans.get(&span) {
                        // Rigid.Memo.expand and Full.fresh: a finite solution
                        // cannot revisit an active span, even before all
                        // invariant equations are known.
                        output.push((*state)?);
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
                            tasks.push(Task::Finish(span));
                            tasks.push(Task::Visit(child));
                        }
                        Node::Arr(..) => {
                            let domain = self.step(&span, true);
                            let result = self.step(&span, false);
                            self.spans.insert(span.clone(), None);
                            tasks.push(Task::Finish(span));
                            tasks.push(Task::Visit(result));
                            tasks.push(Task::Visit(domain));
                        }
                        _ => unreachable!("span contains rigid bounds only"),
                    }
                }
                Task::Finish(span) => {
                    let value = match self.nodes[span.hi[0]] {
                        Node::Field(k, _) => Node::Field(k, output.pop().unwrap()),
                        Node::Arr(..) => {
                            let b = output.pop().unwrap();
                            Node::Arr(output.pop().unwrap(), b)
                        }
                        _ => unreachable!("only composite heads have continuations"),
                    };
                    let i = self.values.intern(value);
                    self.spans.insert(span, Some(i));
                    output.push(i);
                }
            }
        }
        Some(output.pop().expect("the root produced one value"))
    }

    fn root(&self, i: Id) -> Span {
        Span {
            lo: single(self.nodes, &self.edges.lower[i]),
            hi: single(self.nodes, &self.edges.upper[i]),
        }
    }

    fn step(&mut self, span: &Span, domain: bool) -> Span {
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
            lo: self
                .projection
                .gather(self.nodes, &self.edges.lower, lo.iter().filter_map(child)),
            hi: self
                .projection
                .gather(self.nodes, &self.edges.upper, hi.iter().filter_map(child)),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::{Base, Variable};
    use super::*;

    #[test]
    fn both_projections_match_a_direct_union_of_rows() {
        let nodes = [
            Node::Hole(Variable::Ambient(0)),
            Node::Any,
            Node::Atom(Base::Int),
            Node::Atom(Base::Bool),
            Node::Arr(0, 2),
            Node::Arr(0, 3),
            Node::Field(0, 0),
        ];
        let g = Closure::new(&nodes, &[(2, 0), (3, 0), (0, 6), (1, 0)]);
        let mut values = Arena::default();
        let mut round = Round::new(&nodes, &[false], &g, &mut values);
        for mask in 0..32 {
            let s = Span {
                lo: (2..7).filter(|i| (mask & (1 << (i - 2))) != 0).collect(),
                hi: (2..7).filter(|i| (mask & (1 << (i - 2))) == 0).collect(),
            };
            for domain in [false, true] {
                let expected = |xs: &[Id], rows: &[Vec<Id>]| {
                    let mut out = Vec::new();
                    for &x in xs {
                        let key = match (domain, nodes[x]) {
                            (true, Node::Arr(a, _)) => a,
                            (false, Node::Arr(_, b) | Node::Field(_, b)) => b,
                            _ => 1,
                        };
                        out.extend(rows[key].iter().copied().filter(|&i| i >= 2));
                    }
                    out.sort_unstable();
                    out.dedup();
                    out
                };
                let (lo, hi) = if domain {
                    (&s.hi, &s.lo)
                } else {
                    (&s.lo, &s.hi)
                };
                let result = round.step(&s, domain);
                assert_eq!(result.lo, expected(lo, &g.lower));
                assert_eq!(result.hi, expected(hi, &g.upper));
            }
        }
    }

    // Both branches of each arrow lead to the same next span. The
    // last upper bound either terminates the path or forces a cycle.
    const DEPTH: usize = 12;

    fn diamond(last: Node, fixed: bool) -> (bool, usize, usize) {
        let mut nodes: Vec<_> = (0..=DEPTH)
            .map(|i| Node::Hole(Variable::Ambient(i as u64)))
            .collect();
        let mut edges = Vec::new();
        for i in 0..DEPTH {
            let arrow = nodes.len();
            nodes.push(Node::Arr(i + 1, i + 1));
            edges.extend([(i, arrow), (arrow, i)]);
        }
        edges.push((DEPTH, nodes.len()));
        nodes.push(last);
        let graph = Closure::new(&nodes, &edges);
        let mut values = Arena::default();
        let labels = [fixed];
        let mut round = Round::new(&nodes, &labels, &graph, &mut values);
        let result = round.build(round.root(0));
        (result.is_some(), round.visits, round.spans.len())
    }

    #[test]
    fn completed_spans_share_both_arrow_branches() {
        assert_eq!(
            diamond(Node::Atom(Base::Int), false),
            (true, 2 * DEPTH + 1, DEPTH)
        );
    }

    #[test]
    fn active_span_rejects_without_replaying_siblings() {
        for fixed in [false, true] {
            assert_eq!(
                diamond(Node::Field(0, DEPTH), fixed),
                (false, DEPTH + 2, DEPTH + 1)
            );
        }
    }
}
