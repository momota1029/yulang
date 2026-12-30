//! A projected dependency between an argument and a result. Junctions
//! with no tests are contracted. A node may have multiple predecessors,
//! including itself. Replaying a plan does not enumerate paths.
use super::*;

#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct GraphPlan {
    // Node 0 is the input and node 1 the output.
    pub nodes: Vec<(Vec<Id>, Transfer)>,
}

#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Transfer {
    Copy,
    Remove(Vec<Key>),
    Consume(Id, Permission),
}

mod chains;
#[cfg(test)]
pub(super) mod observations;
pub(super) use chains::{ChainBuilder, OpenChains};

#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Plan {
    Graph(GraphPlan),
    Chain(chains::Chain),
}

impl Transfer {
    fn direct(&self, origin: Id) -> bool {
        !matches!(self, Self::Consume(other, _) if *other != origin)
    }
}

impl Plan {
    // §7.3. The question mark denotes an origin carried only by
    // another result row. Subtraction by itself is not a dependency
    // on a consumer. A direct path subsumes a conditional one.
    pub(super) fn conditional(&self, origin: Id) -> bool {
        !self.reaches(|edge| edge.direct(origin))
    }

    pub(super) fn needs_release(&self, origin: Id) -> bool {
        let needs = |edge: &Transfer| {
            matches!(edge, Transfer::Consume(other, mask)
                if *other != origin && !matches!(mask, Permission::Glob))
        };
        match self {
            Plan::Graph(p) => p.nodes.iter().any(|(_, edge)| needs(edge)),
            Plan::Chain(c) => c.steps().any(needs),
        }
    }

    pub(super) fn reaches(&self, pass: impl Fn(&Transfer) -> bool) -> bool {
        self.search(pass, |_| {})
    }

    pub(super) fn search(
        &self,
        pass: impl FnMut(&Transfer) -> bool,
        visit: impl FnMut(Id),
    ) -> bool {
        match self {
            Plan::Graph(p) => p.search(pass, visit),
            Plan::Chain(c) => c.steps().all(pass),
        }
    }
}

impl GraphPlan {
    pub(super) fn reaches(&self, pass: impl Fn(&Transfer) -> bool) -> bool {
        self.search(pass, |_| {})
    }

    fn search(&self, mut pass: impl FnMut(&Transfer) -> bool, mut visit: impl FnMut(Id)) -> bool {
        let mut seen = vec![false; self.nodes.len() + 1];
        let mut work = vec![1];
        while let Some(i) = work.pop() {
            if i == 0 {
                visit(i);
                return true;
            }
            if std::mem::replace(&mut seen[i], true) {
                continue;
            }
            visit(i);
            let (incoming, operation) = &self.nodes[i - 1];
            if pass(operation) {
                work.extend_from_slice(incoming);
            }
        }
        false
    }
}

impl Instance<'_> {
    pub(super) fn replay(&mut self, g: &mut Graph, plan: &GraphPlan, from: Id, to: Id) {
        plan.install(g, from, to, |g, i| self.tail(g, i))
    }
}

impl GraphPlan {
    pub(super) fn install(
        &self,
        g: &mut Graph,
        from: Id,
        to: Id,
        mut resolve: impl FnMut(&mut Graph, Id) -> Id,
    ) {
        let mut rows = vec![from, to];
        rows.extend((1..self.nodes.len()).map(|_| g.row()));
        for (index, (incoming, transfer)) in self.nodes.iter().enumerate() {
            let dst = rows[index + 1];
            let input = match transfer {
                Transfer::Copy => dst,
                Transfer::Remove(keys) => {
                    let r = g.row();
                    let cut = g.residual(r, keys.clone(), dst);
                    if g.callback_rows.contains(&from) {
                        g.callback_rows.insert(cut);
                    }
                    r
                }
                Transfer::Consume(consumer, mask) => {
                    let r = g.row();
                    let target = resolve(g, *consumer);
                    let cut = g.consume(r, target, mask.clone(), dst);
                    if g.callback_rows.contains(&from) {
                        g.callback_rows.insert(cut);
                    }
                    r
                }
            };
            for &j in incoming {
                g.include(rows[j], input);
            }
        }
    }
}
