//! Lower evidence used only while selecting indexed writes. The probe's
//! edges are fixed here. A forced write can add Str to the old contents
//! and to the destination. Direct demands affect only upper bounds.
use super::*;

pub(super) struct WriteBounds {
    budget: usize,
    table: Option<Table>,
}

struct Table {
    after: representations::Successors,
    lower: Vec<Bound>,
    pending: ExpandedPorts,
}

impl WriteBounds {
    pub(super) fn new(g: &Graph) -> Self {
        Self {
            budget: g.ports.len(),
            table: None,
        }
    }

    pub(super) fn read(&mut self, g: &Graph, i: Id) -> Bound {
        if g.before[i].is_empty() {
            return g.ports[i].lower.join(Bound::NEVER);
        }
        // Keep short queries local. Only pay for the transpose if
        // predecessor walks have paid for at least one pass over the ports.
        if self.budget > 0 {
            return g.receiver_evidence(i, |k| {
                self.budget = self.budget.saturating_sub(1 + g.before[k].len())
            });
        }
        self.watch(g);
        let lower = self.table.as_ref().unwrap().lower[i].join(Bound::NEVER);
        #[cfg(test)]
        assert_eq!(lower, g.receiver_bound(i));
        lower
    }

    // A selective wave must already cover every possible successor
    // before skipping the first write. Short scans can stay local.
    pub(super) fn watch(&mut self, g: &Graph) {
        self.budget = 0;
        self.table.get_or_insert_with(|| {
            let after = representations::transpose(g);
            let lower = weak_displays::gather(g, &after);
            Table {
                after,
                lower,
                pending: ExpandedPorts::new(),
            }
        });
        self.flush(|_| {});
    }

    pub(super) fn flush(&mut self, mut changed: impl FnMut(Id)) {
        let Some(table) = &mut self.table else { return };
        // A port can acquire Str at most once. All remaining tags and
        // flags are unchanged. Normalize only at the observation point.
        while let Some(j) = table.pending.pop() {
            let mask = &mut table.lower[j].scalars;
            if !mask.contains(Base::Str) {
                *mask = mask.join(Union::atom(Base::Str));
                changed(j);
                table.pending.extend_from_slice(&table.after[j]);
            }
        }
    }

    pub(super) fn supply_text(&mut self, center: Id, old: Option<Id>) {
        if let Some(table) = &mut self.table {
            table.pending.push(center);
            table.pending.extend(old);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn shared_write_inputs_keep_their_range_and_numeric_evidence_across_text_updates() {
        let mut g = Graph::default();
        let start = g.literal(Bound::scalar(Base::Int));
        let read = g.literal(Bound::RANGE);
        let center = g.port();
        let other = g.literal(Bound::scalar(Base::Rat));
        g.before.extend(center, [start, read, start]);
        g.before.push(read, center);
        g.before.push(other, start);
        let mut bounds = WriteBounds::new(&g);
        for _ in 0..3 {
            assert_eq!(bounds.read(&g, center), g.receiver_bound(center));
        }
        assert!(bounds.table.is_some());
        let text = Bound::scalar(Base::Str);
        g.supply(center, text);
        g.annotate(read, text);
        bounds.supply_text(center, Some(read));
        for id in [center, start, read, other] {
            assert_eq!(bounds.read(&g, id), g.receiver_bound(id));
        }
        g.supply(start, text);
        bounds.supply_text(start, None);
        assert_eq!(bounds.read(&g, other), Bound::scalar(Base::Rat).join(text));
    }
}
