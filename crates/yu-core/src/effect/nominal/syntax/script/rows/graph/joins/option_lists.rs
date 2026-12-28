//! §6.5. Invariance survives an option around a sequence. Find
//! the common element before separating nominal lower bounds, then
//! retain the sequence slots of any remaining mixed payloads.
use super::*;

impl Graph {
    // When every arm constructs a sequence, its option payloads
    // meet at one invariant center, even across chained appends.
    // Probe that center rather than cutting the list edges.
    pub(super) fn list_join_centers(&self, joins: &mut [bool]) {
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
            } else if self.ports[to].literal_center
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
        for &(from, to) in &self.pending {
            if counts.get(&to) == Some(&0)
                && let Some(&center) = self.lists.get(&from)
                && items.contains(&center)
            {
                joins[center] = true;
            }
        }
    }

    // A nil supplies no item. Preserve a single structured payload,
    // and matching list payloads, for the next join or append.
    pub(super) fn option_sources(
        &self,
        shapes: &mut shape::JoinProbe<'_>,
        joins: &mut [bool],
    ) -> Option<()> {
        self.option_reads(shapes, joins)?;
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
            } else if !shapes.unstructured(id) {
                values.include(Heads::One(Payload::Structured(id)));
            } else if supplied[id]
                || self.ports[*item].lower != Bound::NEVER
                || self.ports[*item].top
            {
                *values = Heads::Mixed;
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

    fn option_reads(&self, shapes: &mut shape::JoinProbe<'_>, joins: &[bool]) -> Option<()> {
        // A selection such as [just xs][0] also supplies an option.
        if !self.elements.is_empty() {
            let inputs: PortSet = self
                .pending
                .iter()
                .filter(|&&(_, t)| joins[t])
                .map(|&(s, _)| shapes.representative(s))
                .collect();
            let reads: Vec<_> = self
                .elements
                .iter()
                .filter_map(|(source, key, read)| {
                    if key.as_ref().is_some_and(|s| s.declaration.is_some()) {
                        return None;
                    }
                    let item = shapes.list(*source)?;
                    // A pattern on an indexed option demands its common
                    // head before the individual payloads are separated.
                    if joins[item]
                        && shapes
                            .variant(*read)
                            .is_some_and(|(h, _)| self.option_head(h))
                    {
                        return Some((item, *read));
                    }
                    if !inputs.contains(&shapes.representative(*read))
                        || !shapes.unstructured(*read)
                    {
                        return None;
                    }
                    let (head, _) = shapes.variant(item)?;
                    self.option_head(head).then_some((item, *read))
                })
                .collect();
            if !reads.is_empty() {
                shapes.close_stream(reads.into_iter(), &self.spreads)?;
            }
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
    ) -> Option<()> {
        let mut rows = PortMap::<ProductLinks>::default();
        for &(from, to) in &self.pending {
            if bound((from, to)) && shapes.product(from).is_some() {
                rows.entry(shapes.representative(to))
                    .or_default()
                    .push(from);
            }
        }
        let mut budget = TREE_LIMIT.saturating_add(self.ports.len().saturating_mul(4));
        let mut work = Vec::new();
        for ids in rows.values().filter(|row| row.len() > 1) {
            product_fields(
                ids.iter().filter_map(|&id| shapes.product(id)),
                &mut budget,
                &mut work,
            )?;
        }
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
        sources: &[Id],
        budget: &mut usize,
        shared: &mut Vec<ProductLinks>,
    ) -> Option<()> {
        let payload = |&id: &Id| {
            let (head, item) = shapes.variant(id)?;
            self.option_head(head).then_some(*item)
        };
        let mut work = vec![ProductLinks::from_slice(sources)];
        while let Some(ids) = work.pop() {
            *budget = budget.checked_sub(ids.len())?;
            let lists: ProductLinks = ids
                .iter()
                .copied()
                .filter(|&i| shapes.list(i).is_some())
                .collect();
            if lists.len() > 1
                && lists
                    .iter()
                    .skip(1)
                    .any(|&id| shapes.representative(id) != shapes.representative(lists[0]))
            {
                shared.push(lists);
            }
            let options: ProductLinks = ids.iter().filter_map(payload).collect();
            if options.len() > 1 {
                work.push(options);
            }
            product_fields(
                ids.iter().filter_map(|&id| shapes.product(id)),
                budget,
                &mut work,
            )?;
        }
        Some(())
    }
}

// §4.7b. A name aligns across record widths. Positional fields have
// a shared identity only at the same tuple arity.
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
