//! PendingTuple.opened_iff, product_iff. The SCC chooses a numeric
//! projection. A structural tuple's width is learned independently at
//! each use. Nominal fields still require declaration-site visibility.
use super::*;

#[cfg_attr(
    not(target_family = "wasm"),
    derive(serde::Serialize, serde::Deserialize)
)]
#[derive(Debug, Clone, Copy)]
pub(in super::super) struct Position<T, Input = T> {
    pub input: Input,
    pub index: usize,
    pub result: T,
}

#[derive(Debug, PartialEq, Eq)]
pub(in super::super) enum PositionConflict {
    ShortTuple(usize),
    MixedArity { shorter: usize, longer: usize },
    NonTuple,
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
                || !s.orders.is_empty()
                || !s.arithmetic.is_empty()
                || !matches!(s.template.as_deref(), Some(Template::Positions(_)))
            {
                continue;
            }
            if let Some(arrow) = self.arrow_at(id)
                && self.before[arrow.input].is_empty()
            {
                hidden.insert(arrow.input);
            }
        }
        if !hidden.is_empty() {
            for i in 0..self.ports.len() {
                for from in &self.before[i] {
                    hidden.remove(from);
                }
            }
            for a in self.all_arrows() {
                if let Some(output) = a.output.value() {
                    hidden.remove(&output);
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
            for x in self.ordered_items() {
                hidden.remove(&x);
            }
            for (_, x) in self.variants.values() {
                hidden.remove(x);
            }
        }
        hidden
    }

    fn supplied_tuple_width(&self, input: Id, budget: &mut usize) -> Option<usize> {
        let fields = self
            .item_product(input)
            .filter(|fields| product::tuple(fields))?;
        *budget = budget.checked_sub(fields.len())?;
        // Names sort after indices. With n distinct keys, a maximum
        // index of n - 1 excludes both named fields and gaps.
        let (last, _) = fields.last_key_value()?;
        (*last == Field::Index(fields.len() - 1)).then_some(fields.len())
    }

    // A reopened union need not have a marked source-level branch join.
    // A product lower bound may also meet a scalar on an ordinary edge.
    pub(in super::super) fn has_tuple_alternative(&self) -> bool {
        // The tuple can reach the constructor through a call,
        // an index or a spread. Only the subsequent independent
        // probe can establish that it reaches this receiver.
        !self.products.is_empty()
            && self
                .pending
                .iter()
                .any(|&(_, to)| self.constructor_center(to) || self.branch_join(to))
            || self.defaults.iter().any(|d| {
                !d.thunk
                    && d.missing.is_none()
                    && self.item_product(d.from).is_some_and(product::tuple)
            })
    }

    pub(in super::super) fn mixed_supplied_tuple_widths(&self) -> bool {
        let mut width = None;
        for fields in self
            .provided
            .iter()
            .chain(self.declared_record_presence.keys())
            .filter_map(|&id| self.item_product(id))
            .filter(|fields| product::tuple(fields))
        {
            if width.is_some_and(|n| n != fields.len()) {
                return true;
            }
            width = Some(fields.len());
        }
        false
    }

    // §4.7b, DefaultTuple.no_project_of_length_ne. Even a field
    // present on both alternatives requires a single tuple arity.
    // Inspect only the receiver's supplied lower bounds. A sibling or
    // a product created by another demand provides no width witness.
    pub(in super::super) fn joined_position_conflict(
        &self,
        input: Id,
        index: usize,
        budget: &mut usize,
    ) -> Option<PositionConflict> {
        if self.product_bounds.is_empty() || !self.free_leaf(input) {
            return None;
        }
        let mut seen = HashSet::new();
        let mut work = vec![(input, false)];
        let (mut shortest, mut longest) = (usize::MAX, 0);
        let mut non_tuple = false;
        while let Some((port, alternative)) = work.pop() {
            *budget = budget.checked_sub(1)?;
            if !seen.insert((port, alternative)) {
                continue;
            }
            // A projected field of a spread may be a demand port.
            // Follow its incoming product edges to the actual producer.
            if alternative && let Some(inputs) = self.product_inputs.get(&port) {
                if inputs.len() > budget.saturating_sub(work.len()) {
                    return None;
                }
                work.extend(inputs.iter().map(|&i| (i, true)));
            }
            if alternative && let Some(width) = self.supplied_tuple_width(port, budget) {
                shortest = shortest.min(width);
                longest = longest.max(width);
                if shortest < longest && index >= shortest {
                    return Some(PositionConflict::ShortTuple(shortest));
                }
            }
            // A supplied list or named row rules out projection even
            // when no other arm offers a tuple. Do not count a list
            // shape materialized solely for a consumer.
            if alternative
                && (self.list_sites.get(&port) == Some(&true)
                    || self.list_center(port).is_some_and(|item| {
                        self.ports[item].item_origin != ItemOrigin::Unknown
                            || self.ports[item].list_pin()
                    })
                    || self
                        .products
                        .get(&port)
                        .is_some_and(|row| !product::tuple(row) && self.known_record_sources(port)))
            {
                return Some(PositionConflict::NonTuple);
            }
            non_tuple |= self.ports[port].lower != Bound::NEVER;
            if non_tuple && shortest != usize::MAX {
                return Some(PositionConflict::NonTuple);
            }
            let before = &self.before[port];
            let bounds = self.product_bounds.get(&port).into_iter().flatten();
            let count = before.len() + self.product_bounds.get(&port).map_or(0, |xs| xs.len());
            if count > budget.saturating_sub(work.len()) {
                return None;
            }
            work.extend(before.iter().map(|&i| (i, alternative)));
            work.extend(bounds.map(|&i| (i, true)));
        }
        (shortest < longest).then_some(PositionConflict::MixedArity {
            shorter: shortest,
            longer: longest,
        })
    }

    // Reopening a polymorphic position at a call site imposes the
    // same obligation as a written selector on the supplied value.
    pub(in super::super) fn conflicting_position(&self, positions: &[Position<Id>]) -> bool {
        let mut left = TREE_LIMIT;
        positions.iter().any(|slot| {
            self.joined_position_conflict(slot.input, slot.index, &mut left)
                .is_some()
        })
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
        facts: &mut ReceiverFacts<'_>,
        positions: &mut Vec<Position<Id>>,
        mut declared: impl FnMut(&mut Self, Position<Id>, &str) -> Option<bool>,
    ) -> Option<bool> {
        let solved = facts.graph();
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
            } else if facts.unknown_tuple(slot.input) {
                deferred.push(slot);
            } else if facts.record_kind(slot.input).is_some() {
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
        if !probe.solve()?
            || !self
                .resolve_positions(&mut probe.receiver_facts(), &mut positions, |_, _, _| None)?
        {
            return Some(false);
        }
        for slot in &positions {
            self.position_input(slot.result);
        }
        let ok = self.solve()?;
        self.positions = positions;
        Some(ok)
    }

    pub(in super::super) fn read_only_positions(&self) -> bool {
        !self.has_top
            && self.field_writes.is_empty()
            && self.spreads.is_empty()
            && !self.has_casts()
            && self.pending_calls.is_empty()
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

#[cfg(test)]
mod tests {
    use super::*;

    fn tuple(g: &mut Graph, width: usize, supplied: bool) -> Id {
        let fields = (0..width)
            .map(|i| (Field::Index(i), g.literal(Bound::scalar(Base::Int))))
            .collect();
        let id = g.port();
        g.product(id, fields, supplied);
        id
    }

    #[test]
    fn supplied_width_needs_every_index_and_still_charges_the_whole_tuple() {
        let mut g = Graph::default();
        let dense = tuple(&mut g, 64, true);
        let mut budget = 65;
        assert_eq!(g.supplied_tuple_width(dense, &mut budget), Some(64));
        assert_eq!(budget, 1);
        assert_eq!(g.supplied_tuple_width(dense, &mut budget), None);
        assert_eq!(budget, 1);
        for last in [
            Field::Index(2),
            Field::Index(usize::MAX),
            Field::Name("x".into()),
        ] {
            let id = g.port();
            g.product(id, [(Field::Index(0), dense), (last, dense)].into(), true);
            let mut budget = 2;
            assert_eq!(g.supplied_tuple_width(id, &mut budget), None);
            assert_eq!(budget, 0);
        }
    }

    #[test]
    fn projected_demands_without_other_product_edges_still_require_all_columns() {
        let mut g = Graph::default();
        let source = tuple(&mut g, 8, true);
        let first = g.next_port();
        let budget = g.structural_budget();
        g.tuple_reads.extend([source, source, source]);
        g.reserve_projection_gap(24);
        assert_eq!(g.logical_id(first - 1), first - 1);
        assert_eq!(g.logical_id(first), first + 24);
        assert_eq!(g.structural_budget(), budget + 4 * 24);
        assert_eq!(g.solve(), Some(true));
        assert_eq!(g.required[&source].iter().count(), 8);
    }

    #[test]
    fn reopened_tuples_must_have_a_common_arity_even_for_the_first_position() {
        let mut g = Graph::default();
        let short = tuple(&mut g, 1, true);
        let long = tuple(&mut g, 2, true);
        let out = g.port();
        g.alternative(short, out);
        g.alternative(long, out);
        let alias = g.port();
        g.flow(out, alias);
        assert!(g.mixed_supplied_tuple_widths());
        assert_eq!(g.solve(), Some(true));
        let mut budget = TREE_LIMIT;
        assert_eq!(
            g.joined_position_conflict(out, 1, &mut budget),
            Some(PositionConflict::ShortTuple(1))
        );
        assert_eq!(
            g.joined_position_conflict(alias, 1, &mut budget),
            Some(PositionConflict::ShortTuple(1))
        );
        assert_eq!(
            g.joined_position_conflict(alias, 0, &mut budget),
            Some(PositionConflict::MixedArity {
                shorter: 1,
                longer: 2
            })
        );
    }

    #[test]
    fn a_scalar_must_reach_the_same_receiver_as_a_supplied_tuple() {
        let mut g = Graph::default();
        let row = tuple(&mut g, 2, true);
        let scalar = g.literal(Bound::scalar(Base::Bool));
        let with_scalar = g.port();
        let without_scalar = g.port();
        g.alternative(row, with_scalar);
        g.alternative(row, without_scalar);
        g.flow(scalar, with_scalar);
        assert!(g.has_tuple_alternative());
        assert_eq!(g.solve(), Some(true));
        let mut budget = TREE_LIMIT;
        assert_eq!(
            g.joined_position_conflict(with_scalar, 0, &mut budget),
            Some(PositionConflict::NonTuple)
        );
        assert_eq!(
            g.joined_position_conflict(without_scalar, 0, &mut budget),
            None
        );
    }

    #[test]
    fn position_witnesses_must_be_supplied_and_reach_the_receiver() {
        let mut g = Graph::default();
        let short = tuple(&mut g, 1, true);
        let long = tuple(&mut g, 2, true);
        let demanded = tuple(&mut g, 1, false);
        let same = tuple(&mut g, 2, true);
        let union = g.port();
        g.product_bounds.insert(union, vec![short, long]);
        let unrelated = g.port();
        let only_demand = g.port();
        g.product_bounds.insert(only_demand, vec![demanded, long]);
        let homogeneous = g.port();
        g.product_bounds.insert(homogeneous, vec![long, same]);
        let list = g.list(union, true);
        for (id, index) in [
            (unrelated, 1),
            (only_demand, 1),
            (homogeneous, 2),
            (list, 1),
        ] {
            let mut budget = TREE_LIMIT;
            assert_eq!(g.joined_position_conflict(id, index, &mut budget), None);
        }
        let mut budget = 0;
        assert_eq!(g.joined_position_conflict(union, 1, &mut budget), None);
    }
}
