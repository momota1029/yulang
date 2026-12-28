//! §6.5. Invariance survives an option around a sequence. Find
//! the common element before separating nominal lower bounds, then
//! retain the sequence slots of any remaining mixed payloads.
use super::*;

#[cfg(test)]
mod report;
#[cfg(test)]
mod sources;

impl Graph {
    // When every arm constructs a sequence, its option payloads
    // meet at one invariant center, even across chained appends.
    // Probe that center rather than cutting the list edges.
    pub(super) fn list_join_centers(&self, joins: &mut [bool], cut_options: bool) {
        if self.lists.is_empty()
            || !cut_options && self.elements.is_empty() && !self.deferred_sequences()
        {
            return;
        }
        let mut counts: PortMap<_> = self
            .list_joins()
            .filter(|&id| joins[id])
            .map(|id| (id, 0usize))
            .collect();
        if counts.is_empty() {
            return;
        }
        let mut uses = PortMap::<ProductLinks>::default();
        let mut ready = Vec::new();
        let mut items = PortSet::default();
        for &(from, to) in &self.pending {
            if let Some(n) = counts.get_mut(&to) {
                *n += 1;
                uses.entry(from).or_default().push(to);
                if self.lists.contains_key(&from) {
                    ready.push(from);
                }
            } else if cut_options
                && self.ports[to].literal_center
                && !self.ports[to].joined_items
                && self.option_payload(from).is_some()
                && self.free_leaf(to)
            {
                items.insert(to);
            }
        }
        // Each use is discharged once, when the last operand gets
        // its sequence witness. A cycle cannot witness itself.
        while let Some(id) = ready.pop() {
            if let Some(users) = uses.remove(&id) {
                for to in users {
                    let n = counts.get_mut(&to).unwrap();
                    *n -= 1;
                    if *n == 0 {
                        joins[to] = false;
                        ready.push(to);
                    }
                }
            }
        }
        if items.is_empty() {
            return;
        }
        for &(from, to) in &self.pending {
            if counts.get(&to) == Some(&0)
                && let Some(&center) = self.lists.get(&from)
                && items.contains(&center)
            {
                joins[center] = true;
            }
        }
    }

    // Pattern binders may acquire their list head only after the
    // selected option has been opened. A branch, an index, or the
    // identity callback of a map can forward that same sequence to
    // a subsequent option. Keep the entire interval for that path.
    pub(super) fn restore_list_sources<V: std::borrow::Borrow<(Head, Id)>>(
        &self,
        shapes: &mut shape::Classes<V>,
        joins: &mut [bool],
    ) -> Option<()> {
        let root = |i| shapes.representative(i);
        let mut need = PortMap::<usize>::default();
        let mut uses = PortMap::<ProductLinks>::default();
        for &(from, to) in &self.pending {
            if joins[to] {
                *need.entry(root(to)).or_default() += 1;
                uses.entry(root(from)).or_default().push(root(to));
            }
        }
        if need.is_empty() && !self.deferred_sequences() {
            return Some(());
        }
        let mut reads = PortMap::<ProductLinks>::default();
        for (source, key, item) in &self.elements {
            if key.as_ref().is_none_or(|key| key.declaration.is_none())
                && shapes.unstructured(*item)
            {
                reads.entry(root(*source)).or_default().push(root(*item));
            }
        }
        let mut known = PortMap::default();
        let mut waiting = PortMap::<ProductLinks>::default();
        let mut work: Vec<_> = self
            .lists
            .keys()
            .filter_map(|&id| Some((root(id), root(shapes.list(id)?))))
            .collect();
        #[cfg(test)]
        let mut trace = report::start(self, shapes, joins, &work);
        let mut kept = Vec::new();
        // Queue a whole sequence when all inputs are sequences.
        // A read waits for the stored element to be one as well.
        // Each use and each read is visited at most once.
        while let Some((id, item)) = work.pop() {
            if known.contains_key(&id) {
                continue;
            }
            known.insert(id, item);
            #[cfg(test)]
            if let Some(log) = &mut trace {
                log.visit(id, item);
            }
            if let Some(targets) = uses.remove(&id) {
                for t in targets {
                    let n = need.get_mut(&t).unwrap();
                    *n -= 1;
                    if *n == 0 {
                        work.push((t, item));
                    }
                }
            }
            if let Some(targets) = reads.remove(&id) {
                if let Some(&child) = known.get(&item) {
                    for to in targets {
                        kept.push((item, to));
                        work.push((to, child));
                    }
                } else {
                    waiting.entry(item).or_default().extend(targets);
                }
            }
            if let Some(targets) = waiting.remove(&id) {
                for to in targets {
                    kept.push((id, to));
                    work.push((to, item));
                }
            }
        }
        let projections = kept.len();
        kept.extend(
            self.pending
                .iter()
                .copied()
                .filter(|&(_, to)| joins[to] && need.get(&root(to)) == Some(&0)),
        );
        #[cfg(test)]
        if let Some(log) = trace {
            log.finish(&kept, root);
        }
        if kept.is_empty() {
            return Some(());
        }
        for &(_, to) in &kept[projections..] {
            joins[to] = false;
        }
        shapes.close_stream(kept.into_iter(), &self.spreads)
    }

    // A nil supplies no item. Preserve a single supplied payload even
    // if its structure is still unknown. Matching lists also share a
    // center across payloads.
    pub(super) fn option_sources<V: std::borrow::Borrow<(Head, Id)>>(
        &self,
        shapes: &mut shape::Classes<V>,
        joins: &mut [bool],
    ) -> Option<()> {
        #[derive(Clone, Copy, PartialEq, Eq)]
        enum Payload {
            List,
            Structured(Id),
        }
        let mut rows = PortMap::<Heads<Payload>>::default();
        let mut supplied = vec![false; self.ports.len()];
        for &(_, to) in &self.pending {
            supplied[shapes.representative(to)] = true;
        }
        for &(from, to) in &self.pending {
            if !joins[to] {
                continue;
            }
            let values = rows
                .entry(shapes.representative(to))
                .or_insert(Heads::Empty);
            let Some((_, item)) = shapes.variant(from).filter(|(h, _)| self.option_head(h)) else {
                *values = Heads::Mixed;
                continue;
            };
            let id = shapes.representative(*item);
            if shapes.list(id).is_some() {
                values.include(Heads::One(Payload::List));
            } else if !shapes.unstructured(id)
                || supplied[id]
                || self.ports[*item].lower != Bound::NEVER
                || self.ports[*item].top
            {
                values.include(Heads::One(Payload::Structured(id)));
            }
        }
        let mut kept = Vec::new();
        for &(from, to) in &self.pending {
            if joins[to] && matches!(rows.get(&shapes.representative(to)), Some(Heads::One(_))) {
                kept.push((from, to));
            }
        }
        if !kept.is_empty() {
            for &(_, to) in &kept {
                joins[to] = false;
            }
            shapes.close_stream(kept.into_iter(), &self.spreads)?;
        }
        Some(())
    }

    // A list or option in a product field has its own incoming edges.
    // The surrounding products were cut for this probe, so their field
    // centers are still separate. Compare fresh payload bounds together
    // without reopening a fixed list or unifying different tuple widths.
    pub(super) fn link_field_centers(
        &self,
        shapes: &mut shape::Classes,
        bound: impl Fn((Id, Id)) -> bool,
        slots: &mut Vec<Id>,
        reads: Option<&ItemShapes>,
    ) -> Option<()> {
        let mut forwarded = PortMap::<ProductLinks>::default();
        if !self.covariant_joins.is_empty() {
            for (from, to) in self.pending.iter().copied().chain(self.delayed_items()) {
                if self.covariant_joins.contains(&to)
                    && let Some(item) = shapes.list(from).or_else(|| reads?.classes.list(from))
                    && self.constructor_center(item)
                {
                    forwarded
                        .entry(shapes.representative(to))
                        .or_default()
                        .push(item);
                }
            }
        }
        let mut rows = PortMap::<ProductLinks>::default();
        for &(from, to) in &self.pending {
            if bound((from, to))
                && (shapes.product(from).is_some()
                    || self.joined_child(shapes, from).is_some()
                    || forwarded.contains_key(&shapes.representative(from)))
            {
                rows.entry(shapes.representative(to))
                    .or_default()
                    .push(from);
            }
        }
        let mut budget = TREE_LIMIT.saturating_add(self.ports.len().saturating_mul(4));
        let mut work: Vec<_> = rows.values().filter(|row| row.len() > 1).cloned().collect();
        let mut links = Vec::new();
        while let Some(ids) = work.pop() {
            budget = budget.checked_sub(ids.len())?;
            product_fields(
                ids.iter().filter_map(|&id| shapes.product(id)),
                &mut budget,
                &mut work,
            )?;
            let mut lists = ProductLinks::new();
            let mut options = ProductLinks::new();
            for id in ids {
                if let Some(item) = shapes.list(id)
                    && self.constructor_center(item)
                {
                    lists.push(item);
                } else if let Some(items) = forwarded.get(&shapes.representative(id)) {
                    budget = budget.checked_sub(items.len())?;
                    lists.extend_from_slice(items);
                } else if let Some((head, item)) = shapes.variant(id)
                    && self.option_head(head)
                {
                    options.push(*item);
                }
            }
            for items in [lists, options] {
                if items.len() < 2 {
                    continue;
                }
                if !items.iter().all(|&id| shapes.unstructured(id)) {
                    work.push(items);
                    continue;
                }
                let first = shapes.representative(items[0]);
                if items[1..]
                    .iter()
                    .all(|&id| shapes.representative(id) == first)
                {
                    continue;
                }
                slots.push(first);
                links.extend(items[1..].iter().map(|&item| (first, item)));
                // A cut payload can itself supply another product. Only
                // descend through the original producer edges, keeping
                // the same work budget across repeated aliases.
                let mut children = ProductLinks::new();
                for id in items {
                    if let Some(bounds) = rows.get(&shapes.representative(id)) {
                        budget = budget.checked_sub(bounds.len())?;
                        children.extend_from_slice(bounds);
                    }
                }
                if children.len() > 1 {
                    work.push(children);
                }
            }
        }
        if !links.is_empty() {
            shapes.close_stream(links.into_iter(), &self.spreads)?;
        }
        Some(())
    }

    // §6.5, ArrayVariance.shared_sequence_iff. A nominal difference
    // can separate a whole product. Retain each common sequence slot,
    // including siblings outside the differing option.
    pub(super) fn shared_sequence_slots(
        &self,
        shapes: &shape::JoinProbe<'_>,
        edges: &JoinGraph,
        sources: &[Id],
        budget: &mut usize,
        shared: &mut Vec<ProductLinks>,
    ) -> Option<()> {
        let payload = |&id: &Id| {
            let (head, item) = shapes.variant(id)?;
            self.option_head(head).then_some(*item)
        };
        let mut work = vec![ProductLinks::from_slice(sources)];
        let mut visited = PortSet::default();
        while let Some(mut ids) = work.pop() {
            #[cfg(test)]
            let start = ids.len();
            // SequenceSources.complete. Only expand unstructured
            // sources, once per position. A structural head terminates
            // this walk and can supply children to a separate position.
            visited.clear();
            let mut i = 0;
            while i < ids.len() {
                *budget = budget.checked_sub(1)?;
                let id = shapes.representative(ids[i]);
                i += 1;
                if shapes.unstructured(id) && visited.insert(id) {
                    let sources = &edges[id].incoming;
                    if sources.len() > budget.saturating_sub(ids.len() - i) {
                        return None;
                    }
                    ids.extend_from_slice(sources);
                }
            }
            let lists: ProductLinks = ids
                .iter()
                .copied()
                .filter(|&i| shapes.list(i).is_some())
                .collect();
            #[cfg(test)]
            sources::record(shapes, edges, &ids[..start], &lists);
            if lists.len() > 1
                && lists
                    .iter()
                    .skip(1)
                    .any(|&id| shapes.representative(id) != shapes.representative(lists[0]))
            {
                shared.push(lists);
            }
            #[cfg(test)]
            let before = work.len();
            let options: ProductLinks = ids.iter().filter_map(payload).collect();
            if options.len() > 1 {
                work.push(options);
            }
            product_fields(
                ids.iter().filter_map(|&id| shapes.product(id)),
                budget,
                &mut work,
            )?;
            #[cfg(test)]
            sources::record_rows(self, shapes, &ids, &work[before..]);
        }
        Some(())
    }
}

// §4.7b, SequenceSlots.check_iff. A name aligns across record widths.
// Positional fields share an identity only at the same tuple arity.
fn product_fields<'a>(
    products: impl Iterator<Item = &'a Product<Id>> + Clone,
    budget: &mut usize,
    work: &mut Vec<ProductLinks>,
) -> Option<()> {
    if products.clone().nth(1).is_none() {
        return Some(());
    }
    let mut fields = std::collections::BTreeMap::<_, ProductLinks>::new();
    for product in products {
        *budget = budget.checked_sub(product.len())?;
        let arity = product::tuple(product).then_some(product.len());
        for (key, &item) in product {
            fields.entry((arity, key)).or_default().push(item);
        }
    }
    work.extend(fields.into_values().filter(|ids| ids.len() > 1));
    Some(())
}
