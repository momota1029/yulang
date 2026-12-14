//! Width is directional, even when ports have the same skeleton.
//! Requirements travel towards producers. A missing field travels
//! towards users and rules out a projection on any path from there.
use super::*;

#[derive(Default)]
pub(super) struct Width {
    before: HashMap<Id, Vec<Id>>,
    after: HashMap<Id, Vec<Id>>,
    absent: Vec<(Id, Field)>,
}

impl Width {
    pub(super) fn new(g: &mut Graph) -> Self {
        for (&i, fields) in &g.products {
            if !g.provided.contains(&i) {
                g.required.insert(i, fields.keys().cloned().collect());
            }
        }
        Self::default()
    }

    pub(super) fn align(
        &mut self,
        g: &mut Graph,
        from: Id,
        to: Id,
        shape: &Product<Id>,
        class: &mut Vec<Id>,
        original: usize,
    ) -> Option<()> {
        for id in [from, to] {
            if g.products.contains_key(&id) {
                continue;
            }
            if shape.len() > (original + TREE_LIMIT).saturating_sub(class.len()) {
                return None;
            }
            let items = shape
                .iter()
                .map(|(key, &child)| {
                    class.push(child);
                    (key.clone(), g.port())
                })
                .collect();
            g.products.insert(id, items);
        }
        self.before.entry(to).or_default().push(from);
        self.after.entry(from).or_default().push(to);
        // Products.linked. Do not send effects from a sibling or from
        // a field hidden by a wider record to this requirement.
        for (key, &b) in &g.products[&to] {
            if let Some(&a) = g.products[&from].get(key) {
                if a != b {
                    g.pending.push_back((a, b));
                }
            } else {
                self.absent.push((to, key.clone()));
            }
        }
        Some(())
    }

    pub(super) fn finish(mut self, g: &mut Graph) -> bool {
        if self.before.is_empty() {
            return true;
        }
        // A pattern {} still requires a record, even without any keys.
        let mut records: Vec<_> = g.required.keys().copied().collect();
        while let Some(id) = records.pop() {
            for &p in self.before.get(&id).into_iter().flatten() {
                if let std::collections::hash_map::Entry::Vacant(slot) = g.required.entry(p) {
                    slot.insert(HashSet::new());
                    records.push(p);
                }
            }
        }
        let mut demands: Vec<_> = g
            .required
            .iter()
            .flat_map(|(&id, keys)| keys.iter().map(move |k| (id, k.clone())))
            .collect();
        while let Some((id, k)) = demands.pop() {
            for &p in self.before.get(&id).into_iter().flatten() {
                if g.required.entry(p).or_default().insert(k.clone()) {
                    demands.push((p, k.clone()));
                }
            }
        }
        // Products.guaranteed. An input only guarantees the fields of
        // its public contract, even if another branch provides more.
        let mut work: Vec<_> = g.members.iter().map(|&id| (id, true)).collect();
        let mut seen = HashSet::new();
        while let Some((id, pos)) = work.pop() {
            if !seen.insert((id, pos)) {
                continue;
            }
            if let Some(a) = g.ports[id].arrow {
                work.extend([(a.input, !pos), (a.output, pos)]);
            } else if let Some(fields) = g.products.get(&id) {
                for (key, &item) in fields {
                    if pos || g.requires(id, key) {
                        work.push((item, pos));
                    } else {
                        self.absent.push((id, key.clone()));
                    }
                }
            }
        }
        while let Some((id, k)) = self.absent.pop() {
            if g.requires(id, &k) {
                return false;
            }
            if g.products
                .get_mut(&id)
                .is_some_and(|fields| fields.remove(&k).is_some())
            {
                for &p in self.after.get(&id).into_iter().flatten() {
                    self.absent.push((p, k.clone()));
                }
            }
        }
        true
    }
}

impl Graph {
    // A mixed skeleton may just be a union beyond this projection.
    // Diagnose only a concrete producer flowing into an incompatible
    // demand. Direction matters, including inside arrow arguments.
    pub(super) fn product_conflict<'a>(
        &self,
        edges: impl IntoIterator<Item = &'a (Id, Id)>,
    ) -> bool {
        if self.products.is_empty() {
            return false;
        }
        let mut after = vec![vec![]; self.ports.len()];
        for &(s, t) in edges {
            after[s].push(t);
        }
        #[derive(Clone, Copy, Eq, PartialEq, Hash)]
        enum Shape {
            Scalar,
            Record,
            Tuple(usize),
        }
        let shape = |i| {
            let items = &self.products[&i];
            if product::tuple(items) {
                Shape::Tuple(items.len())
            } else {
                Shape::Record
            }
        };
        let mut work: Vec<_> = self.provided.iter().map(|&i| (i, shape(i))).collect();
        work.extend(
            self.ports
                .iter()
                .enumerate()
                .filter(|(_, p)| p.lower != Bound::default())
                .map(|(i, _)| (i, Shape::Scalar)),
        );
        let mut seen = HashSet::new();
        while let Some((i, actual)) = work.pop() {
            if !seen.insert((i, actual)) {
                continue;
            }
            let p = &self.ports[i];
            if p.needs_arrow
                || (actual != Shape::Scalar && p.upper.is_some())
                || (self.required.contains_key(&i) && actual != shape(i))
            {
                return true;
            }
            work.extend(after[i].iter().map(|&next| (next, actual)));
        }
        false
    }

    pub(super) fn requires(&self, id: Id, key: &Field) -> bool {
        self.required
            .get(&id)
            .is_some_and(|needs| needs.contains(key))
    }
}
