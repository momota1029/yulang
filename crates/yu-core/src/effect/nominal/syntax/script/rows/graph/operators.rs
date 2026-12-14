//! §3.1. Resolve a scalar receiver after application, Fold and
//! accumulator edges are present. A cycle cannot supply its own tag.
use super::*;

impl Graph {
    pub(super) fn resolve_operators(&mut self) -> Option<()> {
        if self.operators.is_empty() {
            return Some(());
        }
        // Collect lower evidence once per component. Never add the
        // precision floor of division as evidence for its own receiver.
        let edges = self
            .ports
            .iter_mut()
            .map(|p| std::mem::take(&mut p.before))
            .collect::<Vec<_>>();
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
        for (port, before) in self.ports.iter_mut().zip(edges) {
            port.before = before;
        }
        let numeric = Bound::scalar(Base::Float);
        let text = Bound::scalar(Base::Str);
        for (receiver, out, op) in std::mem::take(&mut self.operators) {
            let lower = bounds[scc.index[receiver]];
            if lower == Bound::default() || !self.leaf(out) {
                return None;
            }
            let domain = if lower.meet(numeric) == lower {
                if op == Infix::Div {
                    let p = &mut self.ports[out];
                    p.lower = p.lower.join(Bound::scalar(Base::Rat));
                }
                numeric
            } else if op == Infix::Add && lower == text {
                text
            } else {
                return None;
            };
            // Both operand flows already reach the result. Its upper
            // bound propagates backwards through the same cycle.
            self.require(out, domain);
        }
        Some(())
    }
}
