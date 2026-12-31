//! §6.5. A branch, a pattern binding or an indexed read can forward
//! a whole sequence to another construction. Propagate supplied heads
//! in the direction of the value. Unifying those edges prematurely
//! would impose the receiving shape on every alternative.
use super::*;

impl Graph {
    pub(super) fn group_mixed_items(
        &self,
        shapes: &mut shape::Classes,
        mixed: &mut JoinMap<Mixed>,
        candidate: impl Fn((Id, Id)) -> bool,
        reads: Option<&ItemShapes>,
        origins: Option<&PortMap<Id>>,
    ) -> Option<PortSet> {
        let root = |i| shapes.representative(i);
        let mut budget = self.structural_budget();
        let scalars: PortSet = self
            .ports
            .iter()
            .enumerate()
            .filter(|(_, p)| p.lower != Bound::NEVER)
            .map(|(i, _)| root(i))
            .collect();
        let family = |id| {
            let from = origins.and_then(|o| o.get(&id)).copied().unwrap_or(id);
            if self.ports[from].lower != Bound::NEVER {
                return Heads::One(Family::Other);
            }
            self.item_family(shapes, from, scalars.contains(&root(from)))
                .or_else(|| {
                    let view = reads?;
                    self.item_family(&view.classes, from, view.scalar(from))
                })
                .map_or(Heads::Empty, Heads::One)
        };
        let forwarded = self.forward_item_heads(shapes, mixed, reads, family, &mut budget)?;
        let supplied = self.supplied_items(shapes, &forwarded, &mut budget)?;
        // Compare all constructors sharing this center before restoring
        // any of their edges. A later occurrence can introduce a second
        // family, including through just or an indirect product field.
        let mut groups = PortMap::<Heads<Family>>::default();
        for &(from, to) in &self.pending {
            if !self.ports[to].literal_center() || !shapes.unstructured(to) {
                continue;
            }
            let mut head = family(from);
            let payload = self.option_payload(from).is_some() && supplied.contains(&from)
                || shapes.variant(from).is_some_and(|(h, child)| {
                    self.option_head(h) && forwarded.get(&root(*child)) == Some(&Heads::Mixed)
                });
            if payload {
                head = Heads::Mixed;
            }
            if let Some(&others) = forwarded.get(&root(from)) {
                head.include(others);
            }
            if head != Heads::Empty {
                groups.entry(root(to)).or_insert(Heads::Empty).include(head);
            }
        }
        let mut plans = PortMap::default();
        let mut edges = Vec::new();
        for &(from, to) in &self.pending {
            if !self.ports[to].literal_center() {
                continue;
            }
            if groups.get(&root(to)) == Some(&Heads::Mixed) {
                let plan = plans.entry(root(to)).or_insert_with(Mixed::branch);
                mixed.insert(self.join_key(to), plan.clone());
            } else if candidate((from, to)) {
                edges.push((from, to));
            }
        }
        if !edges.is_empty() {
            shapes.close_stream(edges.into_iter(), &self.spreads)?;
        }
        Some(supplied)
    }

    // Defaults with a missing field and thunks are conditional calls.
    // A direct alternative carries its original lower bound unchanged.
    pub(super) fn delayed_items(&self) -> impl Iterator<Item = (Id, Id)> + Clone + '_ {
        self.defaults
            .iter()
            .filter(|d| !d.thunk && d.missing.is_none())
            .map(|d| (d.from, d.to))
            .chain(
                self.product_bounds
                    .iter()
                    .flat_map(|(&to, values)| values.iter().map(move |&from| (from, to))),
            )
    }

    fn item_family(&self, view: &shape::Classes, from: Id, scalar: bool) -> Option<Family> {
        if view.product(from).is_some() {
            Some(Family::Other)
        } else if view.list(from).is_some() {
            Some(Family::List)
        } else if view.variant(from).is_some_and(|(h, _)| self.option_head(h)) {
            Some(Family::Option)
        } else {
            scalar.then_some(Family::Other)
        }
    }

    fn forward_item_heads(
        &self,
        shapes: &shape::Classes,
        mixed: &JoinMap<Mixed>,
        reads: Option<&ItemShapes>,
        family: impl Fn(Id) -> Heads<Family>,
        budget: &mut usize,
    ) -> Option<PortMap<Heads<Family>>> {
        let mut values = PortMap::default();
        if self.covariant_joins.is_empty() && self.elements.is_empty() && self.defaults.is_empty() {
            return Some(values);
        }
        let root = |i| shapes.representative(i);
        let mut next = PortMap::<ProductLinks>::default();
        let mut work = Vec::new();
        let mut link = |from, to| {
            let head = if self.branch_join(to)
                && matches!(
                    mixed.get(&self.join_key(to)),
                    Some(Mixed::Whole | Mixed::Branch(_))
                ) {
                Heads::Mixed
            } else {
                family(from)
            };
            let (from, to) = (root(from), root(to));
            if values.entry(to).or_insert(Heads::Empty).include(head) {
                work.push(to);
            }
            if from != to {
                next.entry(from).or_default().push(to);
            }
        };
        for &(from, to) in &self.pending {
            if !self.branch_join(to) && !self.ports[to].literal_center() {
                continue;
            }
            link(from, to);
            if let Some(fields) = shapes.product(from)
                && let Some(result) = shapes.product(to)
            {
                *budget = budget.checked_sub(result.len())?;
                for (k, &out) in result {
                    if let Some(&input) = fields.get(k) {
                        link(input, out);
                    }
                }
            }
        }
        for (from, to) in self.delayed_items() {
            link(from, to);
        }
        for (source, key, target) in &self.elements {
            if key.as_ref().is_none_or(|k| k.declaration.is_none())
                && let Some(item) = shapes
                    .list(*source)
                    .or_else(|| reads?.classes.list(*source))
            {
                link(item, *target);
            }
        }
        // Each class changes at most twice, from no witness to one
        // family, then to mixed. Cycles cannot create evidence.
        while let Some(from) = work.pop() {
            if let Some(targets) = next.get(&from) {
                let head = values[&from];
                for &to in targets {
                    if values.get_mut(&to).unwrap().include(head) {
                        work.push(to);
                    }
                }
            }
        }
        Some(values)
    }

    // Only a supplied branch can justify a cut. A shape required by a
    // consumer, such as a tuple pattern, does not supply an alternative.
    fn supplied_items(
        &self,
        shapes: &shape::Classes,
        forwarded: &PortMap<Heads<Family>>,
        budget: &mut usize,
    ) -> Option<PortSet> {
        let mut supplied = PortSet::default();
        if forwarded.is_empty() {
            return Some(supplied);
        }
        let root = |i| shapes.representative(i);
        let joins: PortSet = self.covariant_joins.values().map(|&i| root(i)).collect();
        let mut payloads = PortSet::default();
        for &(from, to) in &self.pending {
            let id = root(from);
            if forwarded.get(&id) == Some(&Heads::Mixed)
                || joins.contains(&id) && forwarded.get(&id) == Some(&Heads::One(Family::Other))
            {
                payloads.insert(to);
            }
            if (self.ports[to].literal_center() || self.branch_join(to))
                && let Some(fields) = shapes.product(from)
            {
                *budget = budget.checked_sub(fields.len())?;
                for &child in fields.values() {
                    let id = root(child);
                    if joins.contains(&id) && forwarded.get(&id).is_some_and(|h| *h != Heads::Empty)
                    {
                        supplied.insert(child);
                    }
                }
            }
        }
        for (&id, (h, child)) in &self.variants {
            if self.option_head(h) && payloads.contains(child) {
                supplied.insert(id);
            }
        }
        supplied.extend(
            (0..self.ports.len()).filter(|&i| forwarded.get(&root(i)) == Some(&Heads::Mixed)),
        );
        Some(supplied)
    }
}

// Tuple and scalar alternatives already have their own field comparison.
// This pass distinguishes the families with a child sequence position.
#[derive(Copy, Clone, Eq, PartialEq)]
enum Family {
    List,
    Option,
    Other,
}
