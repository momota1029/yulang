//! PendingTuple.opened_iff, product_iff. The SCC chooses a numeric
//! projection. A structural tuple's width is learned independently at
//! each use. Nominal fields still require declaration-site visibility.
use super::*;

#[derive(Debug, Clone, Copy)]
pub(in super::super) struct Position<T, Input = T> {
    pub input: Input,
    pub index: usize,
    pub result: T,
}

impl Graph {
    pub(in super::super) fn unknown_tuple(&self, input: Id) -> bool {
        self.free_leaf(input)
            && !self.ports[input].annotated
            && self.receiver_bound(input) == Bound::NEVER
    }

    // The selected port may itself be a callback with a latent row.
    // Its negative interface must remain open during role selection,
    // including a join with a known literal. Never infer it as never.
    pub(in super::super) fn position_input(&mut self, item: Id) {
        let sink = self.port();
        let row = self.row();
        let view = self.arrow(item, sink, row);
        self.projections.push(view);
    }

    // Alias only the requested slot. The other product variables are
    // fresh, so a sibling contributes neither a type nor a latent row.
    // The probe provides a width only. Its port IDs are private to it.
    pub(in super::super) fn project_position(&mut self, d: Position<Id>, width: usize) -> bool {
        #[cfg(test)]
        let first = self.ports.len();
        if d.index >= width {
            #[cfg(test)]
            d.observe(width, first, None);
            return false;
        }
        let fields = (0..width)
            .map(|k| {
                (
                    Field::Index(k),
                    if k == d.index { d.result } else { self.port() },
                )
            })
            .collect();
        #[cfg(test)]
        d.observe(width, first, Some(&fields));
        let demand = self.port();
        self.product(demand, fields, false);
        self.flow(d.input, demand);
        true
    }
}

// Compare the actual graph ports with the independent Lean allocation.
// Check both a discarded projection and aliasing a sibling to the result.
#[cfg(test)]
impl Position<Id> {
    fn observe(self, width: usize, first: Id, fields: Option<&Product<Id>>) {
        attached::output_replay::observe(|log| {
            let check = format!(
                "Yulang.UnifiedInference.PendingTuple.Allocation.check {width} {first} {} {}",
                self.index, self.result
            );
            let Some(fields) = fields else {
                log.cover("missing position", true);
                log.insert(format!("{check} none = true"));
                log.insert(format!("{check} (some []) = false"));
                return;
            };
            assert_eq!(fields.len(), width);
            let mut ports: Vec<_> = (0..width).map(|i| fields[&Field::Index(i)]).collect();
            log.insert(format!("{check} (some {ports:?}) = true"));
            log.insert(format!("{check} none = false"));
            if width > 1 {
                log.cover("unrelated sibling positions", width > 2);
                let other = usize::from(self.index == 0);
                ports[other] = self.result;
                log.insert(format!("{check} (some {ports:?}) = false"));
            }
        });
    }
}
