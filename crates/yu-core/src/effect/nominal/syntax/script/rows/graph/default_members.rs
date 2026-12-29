//! Read the dependency on the abstract receiver before selecting an impl.
use super::*;

impl Graph {
    pub(in super::super) fn supplies(&self, from: Id, to: Id) -> bool {
        let mut seen = false;
        visit(to, |i| &self.ports[i].before, |i| seen |= i == from);
        seen
    }

    pub(in super::super) fn scalar_demand(&self, id: Id) -> Option<Base> {
        let bound = self.ports[id].upper?;
        bound
            .scalars
            .sole_atom()
            .filter(|&b| bound == Bound::scalar(b))
    }

    pub(in super::super) fn exposes_row(&self, from: Id, to: Id) -> bool {
        let mut seen = false;
        visit(to, |i| &self.rows[i], |i| seen |= i == from);
        seen
    }
}
