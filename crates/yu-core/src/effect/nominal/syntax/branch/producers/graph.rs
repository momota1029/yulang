//! Tail edges include both alternatives. Propagate the presence of a
//! pending request backwards, then take the least reachable row for each
//! requested receiver. No edge is created by guessing a method.
use super::{Cause, Diagnostic, Draft, Node, Pending, Source, Summary, error, literal};
use std::collections::HashSet;

pub(super) struct Graph {
    nodes: Vec<NodeInfo>,
    active: Vec<bool>,
}

#[derive(Default)]
struct NodeInfo {
    calls: Vec<usize>,
    local: Summary,
}

impl Graph {
    pub fn new(source: &[Source]) -> Self {
        let mut nodes: Vec<_> = (0..source.len()).map(|_| NodeInfo::default()).collect();
        let mut dependents = vec![Vec::new(); source.len()];
        let mut work = Vec::new();
        let mut active = vec![false; source.len()];
        // The driver evaluates a value, never a forwarded computation.
        for (i, f) in source.iter().enumerate().skip(1) {
            let node = &mut nodes[i];
            node.collect(&f.body);
            for &j in &node.calls {
                dependents[j].push(i);
            }
            if !node.local.row.is_empty() {
                work.push(i);
                active[i] = true;
            }
        }
        while let Some(i) = work.pop() {
            for &j in &dependents[i] {
                if !std::mem::replace(&mut active[j], true) {
                    work.push(j);
                }
            }
        }
        Self { nodes, active }
    }

    pub fn open(&self, i: usize) -> bool {
        self.active[i]
    }

    pub fn scan(&self, root: usize) -> (Vec<usize>, Summary) {
        let mut work = vec![root];
        let mut seen = HashSet::new();
        let mut order = Vec::new();
        let mut summary = Summary::default();
        while let Some(i) = work.pop() {
            if !seen.insert(i) {
                continue;
            }
            order.push(i);
            let node = &self.nodes[i];
            summary.merge(node.local.clone());
            work.extend(node.calls.iter().rev().copied().filter(|&j| self.open(j)));
        }
        (order, summary)
    }

    pub fn unhandled(&self, i: usize, site: &Node) -> Diagnostic {
        let (_, s) = self.scan(i);
        let m = s
            .row
            .into_iter()
            .min_by_key(|m| (m.parent, m.op))
            .expect("open producer has a reachable request");
        error(site, Cause::Unhandled(m))
    }
}

impl NodeInfo {
    fn collect(&mut self, x: &Draft) {
        match x {
            Draft::Call(i, _) => self.calls.push(*i),
            Draft::Branch(_, a, b) => {
                self.collect(a);
                self.collect(b);
            }
            Draft::Action(p) => {
                if let Pending::Local(a, _) = p.as_ref() {
                    self.local.merge(a.summary().clone());
                }
            }
            Draft::Literal(v) => {
                if let Some(a) = literal(v) {
                    self.local.merge(a.summary().clone());
                }
            }
            _ => {}
        }
    }
}
