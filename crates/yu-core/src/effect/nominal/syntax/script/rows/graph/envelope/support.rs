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

pub(in super::super::super) struct Support {
    shapes: shape::Classes,
    marks: Vec<Mark>,
}

impl Graph {
    pub(in super::super::super) fn receiver_support(&self) -> Option<Support> {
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
        let model = Envelope::build(self)?;
        if !model.reads.complete(self) || !model.covers_literals(self) {
            return None;
        }
        let shapes = model.shapes;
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

impl Support {
    pub(in super::super::super) fn open(&self, i: Id) -> bool {
        self.shapes.unstructured(i) && !self.marks[self.shapes.representative(i)].supplied
    }

    pub(in super::super::super) fn record(&self, g: &Graph, i: Id) -> bool {
        g.products.contains_key(&i) || self.marks[i].touched && self.shapes.product(i).is_some()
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
