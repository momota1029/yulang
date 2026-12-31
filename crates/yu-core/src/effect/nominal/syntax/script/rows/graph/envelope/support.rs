//! ReceiverSupport. Absence is proved on a whole colour. Presence
//! needs a non-reflexive inequality that will actually be aligned.
use super::*;

#[derive(Clone, Copy, Default)]
struct Mark {
    // Indexed by colour, for possible suppliers in this probe.
    supplied: bool,
    // Indexed by occurrence, independent of its neighbours' colours.
    touched: bool,
}

// One attempted receiver wave and its immediate decision probe.
// Never keep this across an edit to the collector.
#[derive(Default)]
pub(in super::super::super) struct ReceiverCut {
    saved: std::cell::OnceCell<Option<Envelope>>,
}

impl ReceiverCut {
    fn into_plan(self, g: &Graph) -> Option<ShapeWork> {
        let model = self.saved.into_inner().flatten()?;
        // Dropping operators and output tables only weakens covers_queries.
        // position_input adds ports. Pending reads add equations.
        if !g.decision_only
            || !g.positions.is_empty()
            || !g.pending_reads.is_empty()
            || model.shapes.len() != g.ports.len()
            || !g.has_structured_bounds()
        {
            return None;
        }
        debug_assert!(
            g.pending_calls.is_empty() && g.defaults.is_empty() && g.indexed_writes.is_empty()
        );
        Some(ShapeWork::Closed(model))
    }

    pub(in super::super::super) fn solve(self, g: &mut Graph, parent: &mut Graph) -> Option<bool> {
        let Some(mut plan) = self.into_plan(g) else {
            // position_input always adds a port. Pending reads would
            // append edges before literal preparation. Calls and writes
            // can rewrite the stream even without a literal plan.
            let pristine = g.decision_only
                && !g.defaults.is_empty()
                && g.ports.len() == parent.ports.len()
                && g.pending_reads.is_empty()
                && g.pending_calls.is_empty()
                && g.indexed_writes.is_empty()
                && g.casts.is_none()
                && g.families.is_none();
            return g.solve_from(pristine.then_some(parent));
        };
        // SolveHandoff.handoff. No calls, defaults or pending reads.
        // prepare_literals would either return this model or defer
        // to the same closure in align_products.
        #[cfg(test)]
        let reference = g.clone().solve();
        let result = g.solve_inner(Some(&mut plan));
        #[cfg(test)]
        assert_eq!(result, reference);
        result
    }
}

pub(in super::super::super) struct Support<'a> {
    shapes: &'a shape::Classes,
    marks: Vec<Mark>,
}

impl Graph {
    pub(in super::super::super) fn receiver_support<'a>(
        &self,
        cut: &'a ReceiverCut,
    ) -> Option<Support<'a>> {
        // New constraints not accounted for by this envelope can
        // supply a previously open receiver, or cut a required edge.
        if !self.pending_calls.is_empty()
            || !self.indexed_writes.is_empty()
            || !self.defaults.is_empty()
            || self.casts.is_some()
            || self.families.is_some()
            || !self.shared.values.is_empty()
            || !self.quantified.is_empty()
            || !self.rigid.is_empty()
            || self.may_meet_option_inputs()
            || self
                .variants
                .values()
                .any(|(h, _)| h.owner == Nominal::Reference)
        {
            return None;
        }
        let model = cut
            .saved
            .get_or_init(|| Envelope::build(self).filter(|m| m.covers_literals(self)))
            .as_ref()?;
        if !model.reads.complete(self) {
            return None;
        }
        let shapes = &model.shapes;
        let mut marks = vec![Mark::default(); shapes.len()];
        let mut mark = |i| marks[shapes.representative(i)].supplied = true;
        for (i, p) in self.ports.iter().enumerate() {
            if p.lower != Bound::NEVER || p.upper.is_some() {
                mark(i);
            }
            // These earlier edges are outside the closure. A lower
            // can enter at i and an upper can travel back to j.
            for &j in &self.before[i] {
                mark(i);
                mark(j);
            }
        }
        // Installing an Index observation also imposes an Int cap.
        for (_, key, _) in &self.elements {
            if let Some(key) = key {
                mark(key.port);
            }
        }
        for &(x, y, _) in &self.operators {
            mark(x);
            mark(y);
        }
        for &(x, y, _) in &self.comparisons {
            mark(x);
            mark(y);
        }

        let mut touch = |x: Id, y: Id| {
            if x != y {
                marks[x].touched = true;
                marks[y].touched = true;
            }
        };
        for &(s, t) in &self.pending {
            touch(s, t);
            // ReceiverSupport.sent. Witness just the two written
            // endpoints. No speculative allocation of fresh children.
            if s != t
                && let (Some(a), Some(b)) = (self.arrow_at(s), self.arrow_at(t))
            {
                touch(b.input, a.input);
                touch(a.output, b.output);
            }
        }
        Some(Support { shapes, marks })
    }
}

impl Support<'_> {
    pub(in super::super::super) fn open(&self, i: Id) -> bool {
        self.shapes.unstructured(i) && !self.marks[self.shapes.representative(i)].supplied
    }

    pub(in super::super::super) fn record(&self, g: &Graph, i: Id) -> bool {
        g.has_product(i) || self.marks[i].touched && self.shapes.product(i).is_some()
    }

    pub(in super::super::super) fn collection(&self, i: Id) -> Option<Collection> {
        if self.open(i) {
            Some(Collection::Open)
        } else if self.marks[i].touched && self.shapes.list(i).is_some() {
            Some(Collection::List)
        } else {
            None
        }
    }
}

#[cfg(test)]
impl Graph {
    pub(in super::super::super) fn assert_read_order(&self, other: &Graph) {
        assert_eq!(self.pending, other.pending);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unfinished_reads_still_have_the_same_decision_closure() {
        let mut g = Graph::default();
        let (xs, item, open, result) = (g.port(), g.port(), g.port(), g.port());
        g.bind_list(xs, item, true);
        g.elements.push((open, None, result));
        let cut = ReceiverCut::default();
        assert!(g.receiver_support(&cut).is_none());
        let mut probe = g.decision_probe();
        assert!(matches!(cut.into_plan(&probe), Some(ShapeWork::Closed(_))));
        let cut = ReceiverCut::default();
        assert!(g.receiver_support(&cut).is_none());
        let mut reference = g.decision_probe();
        assert_eq!(cut.solve(&mut probe, &mut g), reference.solve());
        assert_eq!(probe.pending, reference.pending);
        assert_eq!(probe.elements.len(), reference.elements.len());
    }

    #[test]
    fn new_equations_and_the_scalar_path_do_not_take_the_model() {
        let mut g = Graph::default();
        let (xs, item) = (g.port(), g.port());
        let cut = ReceiverCut::default();
        assert!(g.receiver_support(&cut).is_some());
        assert!(cut.into_plan(&g.decision_probe()).is_none());
        g.bind_list(xs, item, true);
        let cut = ReceiverCut::default();
        assert!(g.receiver_support(&cut).is_some());
        let mut probe = g.decision_probe();
        probe.position_input(item);
        assert!(cut.into_plan(&probe).is_none());
        let cut = ReceiverCut::default();
        assert!(g.receiver_support(&cut).is_some());
        let mut probe = g.decision_probe();
        probe.pending_reads.push((xs, item));
        assert!(cut.into_plan(&probe).is_none());
    }
}
