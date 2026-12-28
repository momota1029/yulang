//! Inspect the supplied tuple components of computed list elements.
//! The probe omits the item equations at each constructor. Only
//! individual reads and copies with a known layout can reopen them.
use super::*;

impl Graph {
    // A demanded structural head cannot be split. Restore those
    // edges in the probe before judging a downstream arm which
    // forwards its payload. Keep every real obligation on the graph.
    pub(super) fn restore_join_demands(
        &self,
        shapes: &mut shape::JoinProbe<'_>,
        joins: &mut [bool],
        cut_options: bool,
    ) -> Option<()> {
        if !self.lists.is_empty() && !self.elements.is_empty() {
            self.join_reads(shapes, joins)?;
        }
        if cut_options {
            self.option_sources(shapes, joins)?;
        }
        let kept: Vec<_> = self
            .pending
            .iter()
            .copied()
            .filter(|&(_, t)| joins[t] && !shapes.unstructured(t))
            .collect();
        if !kept.is_empty() {
            for &(_, to) in &kept {
                joins[to] = false;
            }
            shapes.close_stream(kept.into_iter(), &self.spreads)?;
        }
        if cut_options {
            self.restore_list_sources(shapes, joins)?;
        }
        Some(())
    }

    // In [(i, just xs)][0].1 the pattern on the field reveals the
    // required head. Conversely a read that supplies a branch can
    // inherit the element head. Keep unrelated reads out of this probe.
    fn join_reads(&self, shapes: &mut shape::JoinProbe<'_>, joins: &[bool]) -> Option<()> {
        let structural = |id| {
            shapes.list(id).is_some()
                || shapes.product(id).is_some()
                || shapes
                    .variant(id)
                    .is_some_and(|(head, _)| self.option_head(head))
        };
        let mut inputs = None;
        let mut reads = Vec::new();
        for (source, key, read) in &self.elements {
            if key.as_ref().is_some_and(|s| s.declaration.is_some()) {
                continue;
            }
            let Some(item) = shapes.list(*source) else {
                continue;
            };
            if structural(*read) {
                reads.push((item, *read));
            } else if shapes.unstructured(*read) && structural(item) {
                let inputs = inputs.get_or_insert_with(|| {
                    self.pending
                        .iter()
                        .filter(|&&(_, t)| joins[t])
                        .map(|&(s, _)| shapes.representative(s))
                        .collect::<PortSet>()
                });
                if inputs.contains(&shapes.representative(*read)) {
                    reads.push((item, *read));
                }
            }
        }
        if !reads.is_empty() {
            shapes.close_stream(reads.into_iter(), &self.spreads)?;
        }
        Some(())
    }

    // A spread or index reads its original center. Inspect its layout
    // without imposing the enclosing construction on the source.
    pub(super) fn literal_reads(
        &self,
        inputs: &PortMap<ProductLinks>,
    ) -> Option<(ItemShapes, PortMap<Id>)> {
        if inputs.is_empty()
            || (self.elements.is_empty()
                && self.provided.is_empty()
                && self.declared_record_presence.is_empty())
        {
            return None;
        }
        let multiple = inputs.values().any(|xs| xs.len() > 1);
        let grouped = self.lists.len() >= 2
            && (self.list_joins().next().is_some() || inputs.len() > 1 && multiple);
        if !grouped && !multiple {
            return None;
        }
        let candidates = inputs
            .iter()
            .filter(|(_, values)| grouped || values.len() > 1);
        let mut left = TREE_LIMIT.saturating_add(self.ports.len().saturating_mul(4));
        if !candidates.clone().any(|(_, values)| {
            values
                .iter()
                .any(|&v| self.pending_item(v, FIELD_DEPTH, &mut left))
        }) {
            return None;
        }
        // Cut all the constructors being compared. Keeping one direct
        // tuple in the stream can force its neighbour to the same width
        // before a forwarded argument has even been inspected.
        let mut shapes = self.initial_shapes();
        let links = self.pending.iter().copied().filter(|&(from, to)| {
            !inputs
                .get(&to)
                .is_some_and(|values| grouped || values.len() > 1)
                && !(self.covariant_joins.contains(&to) && self.item_product(from).is_some())
        });
        shapes.close_stream(links, &self.spreads)?;
        // Reopen homogeneous sources first. A read of a selected
        // sequence supplies its element to this literal, not the
        // sequence's invariant interval.
        if !self.elements.is_empty() && self.lists.len() >= 2 {
            let mut joins = vec![false; self.ports.len()];
            for (&id, _) in candidates.clone() {
                joins[id] = true;
            }
            if self.option_owner.is_some() && !self.variants.is_empty() {
                self.option_sources(&mut shapes, &mut joins)?;
            }
            self.restore_list_sources(&mut shapes, &mut joins)?;
        }
        let reads: PortMap<_> = self
            .elements
            .iter()
            .filter_map(|&(source, _, item)| Some((item, shapes.list(source)?)))
            .collect();
        // Reconnect forwarded sources, as in [..[..xs], y].
        // A later map or index of the join must not reconnect the
        // very bounds being compared.
        let joined: PortSet = self
            .list_joins()
            .filter_map(|id| shapes.list(id))
            .map(|item| shapes.representative(item))
            .collect();
        let forwarded: PortSet = reads.values().map(|&i| shapes.representative(i)).collect();
        let mut copies = Vec::new();
        for (&id, edges) in candidates.clone() {
            let root = shapes.representative(id);
            if !forwarded.contains(&root) || joined.contains(&root) {
                continue;
            }
            // A read can also come from a homogeneous literal with
            // several rows. Reconnect all its supplied rows together.
            if edges.len() > 1
                && (edges
                    .iter()
                    .any(|&v| self.pending_item(v, FIELD_DEPTH, &mut left))
                    || left < edges.len()
                    || self
                        .mixed_fields(edges, FIELD_DEPTH, &mut left, None)
                        .is_some())
            {
                continue;
            }
            copies.extend(edges.iter().map(|&from| (from, id)));
        }
        shapes.close_stream(
            reads
                .iter()
                .map(|(&item, &center)| (center, item))
                .chain(copies),
            &self.spreads,
        )?;
        if self.option_owner.is_some() && !self.variants.is_empty() {
            self.selected_option_fields(&mut shapes, candidates.clone(), joined)?;
        }
        // A callback can forward the item through a call or a local
        // binding. Only a producer or an explicit tuple annotation
        // can witness its width. A demand from a pattern cannot.
        let supplied: PortSet = self
            .provided
            .iter()
            .chain(self.declared_record_presence.keys())
            .filter(|&&id| self.item_product(id).is_some())
            .map(|&id| shapes.representative(id))
            .collect();
        let mut scalars = vec![false; shapes.len()];
        for (i, p) in self.ports.iter().enumerate() {
            if p.lower != Bound::NEVER && shapes.unstructured(i) {
                scalars[shapes.representative(i)] = true;
            }
        }
        // A later read may consume the joined value, but is not one of
        // the supplied elements. Leave it on its ordinary outgoing edge.
        let mut origins = PortMap::default();
        for (_, edges) in candidates {
            for &input in edges {
                if let Some(&center) = reads.get(&input) {
                    if !shapes.unstructured(center) || scalars[shapes.representative(center)] {
                        origins.insert(input, center);
                    }
                } else if supplied.contains(&shapes.representative(input)) {
                    origins.insert(input, input);
                }
            }
        }
        // An option wraps its payload with an ordinary incoming
        // edge, e.g. just xs[0]. The selection contributes a lower
        // bound to the fresh payload, not the whole list contract.
        if !self.variants.is_empty() && self.option_owner.is_some() {
            let payloads: PortSet = self
                .variants
                .values()
                .filter_map(|(head, id)| self.option_head(head).then_some(*id))
                .collect();
            for &(from, to) in &self.pending {
                if !payloads.contains(&to) {
                    continue;
                }
                if let Some(&item) = reads.get(&from) {
                    origins.insert(from, item);
                } else if supplied.contains(&shapes.representative(from))
                    || scalars[shapes.representative(from)]
                {
                    origins.insert(from, from);
                }
            }
        }
        Some((
            ItemShapes {
                classes: shapes,
                scalars,
            },
            origins,
        ))
    }

    // A case on a selected option can forward its payload to
    // another element. Restore only the selected fields here:
    // sibling fields may still hold unrelated computed inputs.
    fn selected_option_fields<'a>(
        &self,
        shapes: &mut shape::Classes,
        candidates: impl Iterator<Item = (&'a Id, &'a ProductLinks)>,
        joined: PortSet,
    ) -> Option<()> {
        let joined: PortSet = joined
            .into_iter()
            .map(|i| shapes.representative(i))
            .collect();
        let mut seen = rustc_hash::FxHashSet::default();
        let mut left = TREE_LIMIT.saturating_add(self.ports.len().saturating_mul(4));
        let option = |id| shapes.variant(id).is_some_and(|(h, _)| self.option_head(h));
        let mut fields = Vec::new();
        let mut work = Vec::new();
        for (&id, edges) in candidates {
            if shapes.product(id).is_none() || joined.contains(&shapes.representative(id)) {
                continue;
            }
            work.extend(edges.iter().map(|&from| (from, id)));
        }
        while let Some((from, id)) = work.pop() {
            let (Some(row), Some(demand)) = (self.item_product(from), shapes.product(id)) else {
                continue;
            };
            if !seen.insert((from, shapes.representative(id))) {
                continue;
            }
            left = left.checked_sub(row.len())?;
            for (key, &field) in row {
                let Some(&target) = demand.get(key) else {
                    continue;
                };
                if option(field) && option(target) {
                    fields.push((field, target));
                } else if self.item_product(field).is_some() {
                    work.push((field, target));
                }
            }
        }
        if !fields.is_empty() {
            shapes.close_stream(fields.into_iter(), &self.spreads)?;
        }
        Some(())
    }

    // Skip the independent probe for already supplied literal
    // components. A call or a read can also supply a nested field.
    fn pending_item(&self, id: Id, depth: usize, left: &mut usize) -> bool {
        if depth == 0 || *left == 0 {
            return false;
        }
        *left -= 1;
        if self.ports[id].lower != Bound::NEVER {
            return false;
        }
        match self.item_product(id) {
            Some(row) => {
                (product::tuple(row) || !self.elements.is_empty())
                    && row.len() <= *left
                    && row
                        .values()
                        .any(|&child| self.pending_item(child, depth - 1, left))
            }
            None => {
                // A just payload can itself be a pending read. Replaying
                // all constructors before the reads would equate the
                // widths again when the resulting array is indexed.
                !self.lists.contains_key(&id)
                    && self.ports[id].arrow.is_none()
                    && (!self.variants.contains_key(&id)
                        || (!self.elements.is_empty() || !self.declared_record_presence.is_empty())
                            && self.option_payload(id).is_some())
            }
        }
    }
}
