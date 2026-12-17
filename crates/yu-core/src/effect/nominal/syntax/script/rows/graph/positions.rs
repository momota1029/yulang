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
    // §4.7. A local prefix is checked before its remaining formal is
    // supplied. Uses reopen its scheme at fresh ports. Only this private
    // check admits the bottom-tuple witness of PendingTuple.Local.close_iff.
    // Require no caller, no sharing, no dictionary, and no other consumer.
    // The caller additionally checks absence from the exported inputs.
    pub(super) fn private_position_inputs(&self) -> HashSet<Id> {
        let mut hidden = HashSet::new();
        if !self.shared.is_empty() {
            return hidden;
        }
        for (&id, local) in &self.locals {
            let s = &local.scheme;
            if s.stored.is_some()
                || s.captures.is_some()
                || !s.elements.is_empty()
                || !s.displays.is_empty()
                || !s.arithmetic.is_empty()
                || !matches!(s.template.as_deref(), Some(Template::Positions(_)))
            {
                continue;
            }
            if let Some(arrow) = self.ports[id].arrow
                && self.ports[arrow.input].before.is_empty()
            {
                hidden.insert(arrow.input);
            }
        }
        if !hidden.is_empty() {
            for p in &self.ports {
                for from in &p.before {
                    hidden.remove(from);
                }
                if let Some(a) = p.arrow {
                    hidden.remove(&a.output);
                }
            }
            for slot in &self.positions {
                hidden.remove(&slot.result);
            }
            for fields in self.products.values() {
                for x in fields.values() {
                    hidden.remove(x);
                }
            }
            for x in self.lists.values() {
                hidden.remove(x);
            }
            for (_, x) in self.variants.values() {
                hidden.remove(x);
            }
        }
        hidden
    }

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

    // PendingTuple.Shared.ready_iff. A wave either opens a known layout
    // at its actual width or keeps the entire obligation for later.
    pub(in super::super) fn resolve_positions(
        &mut self,
        solved: &Self,
        positions: &mut Vec<Position<Id>>,
        mut declared: impl FnMut(&mut Self, Position<Id>, &str) -> Option<bool>,
    ) -> Option<bool> {
        let mut deferred = Vec::new();
        for slot in positions.drain(..) {
            if let Some(fields) = solved.products.get(&slot.input) {
                if !product::tuple(fields) || !self.project_position(slot, fields.len()) {
                    return Some(false);
                }
            } else if let Some(owner) = solved.declared_owner(slot.input) {
                if !declared(self, slot, owner)? {
                    return Some(false);
                }
            } else if solved.unknown_tuple(slot.input) {
                deferred.push(slot);
            } else if solved.record_kind(slot.input).is_some() {
                return Some(false);
            } else {
                return None;
            }
        }
        *positions = deferred;
        Some(true)
    }

    // Weak coordinates are identified before applying any numeric demand.
    // A later component may now supply an anonymous tuple's width.
    // Without a declaration environment, do not infer nominal layouts.
    pub(in super::super) fn solve_stored(&mut self) -> Option<bool> {
        if self.positions.is_empty() {
            return self.solve();
        }
        let mut positions = std::mem::take(&mut self.positions);
        let mut probe = self.probe();
        for slot in &positions {
            probe.tuple_reads.push(slot.input);
            probe.position_input(slot.result);
        }
        if !probe.solve()? || !self.resolve_positions(&probe, &mut positions, |_, _, _| None)? {
            return Some(false);
        }
        for slot in &positions {
            self.position_input(slot.result);
        }
        let ok = self.solve()?;
        self.positions = positions;
        Some(ok)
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
    pub(in super::super) fn observe_weak(self, g: &Graph, owner: Id, i: Id, index: usize, r: Id) {
        attached::output_replay::observe(|log| {
            // Preserve the original coordinates of this binding. Its
            // address itself need not be emitted into the Lean artifact.
            let slots: Vec<_> = g
                .shared
                .values
                .iter()
                .filter_map(|(&(key, id), &actual)| (key == owner).then_some((id, actual)))
                .collect();
            let check = format!(
                "Yulang.UnifiedInference.PendingTuple.Shared.check {slots:?} {i} {index} {r} {} {}",
                self.input, self.index
            );
            log.cover("weak tuple coordinates", true);
            log.insert(format!("{check} {} = true", self.result));
            log.insert(format!("{check} {} = false", self.result + 1));
        });
    }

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
