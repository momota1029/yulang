//! §4.7, §6.5. Literal elements flow into a fresh center. Transferring
//! an existing list links centers in both directions. Only real value
//! edges identify centers, never the shared skeleton of a hidden field.
use super::*;

impl Graph {
    // Neither for nor Index fixes a receiver's constructor. A resolved
    // element may supply a list witness for a subsequent demand.
    pub(super) fn resolve_elements(&mut self, shapes: &mut shape::Classes) -> Option<()> {
        while (!self.folds.is_empty() || !self.indices.is_empty())
            && (!self.lists.is_empty() || !self.variants.is_empty())
        {
            let mut equations = VecDeque::new();
            let folds = std::mem::take(&mut self.folds)
                .into_iter()
                .map(|(xs, x)| (xs, None, x));
            let reads = std::mem::take(&mut self.indices)
                .into_iter()
                .map(|(xs, i, x)| (xs, Some(i), x));
            for (source, key, item) in folds.chain(reads) {
                if let Some(element) = shapes.list(source) {
                    if let Some(key) = key {
                        self.require(key, Bound::scalar(Base::Int));
                        #[cfg(test)]
                        self.reads.push((source, key, item));
                    }
                    equations.push_back((element, item));
                    // The skeleton only determines the shape. Attach
                    // the demand at this particular receiver, so width
                    // and value flow select its own actual center.
                    let center = *self.lists.entry(source).or_insert(item);
                    self.flow(center, item);
                } else if let Some(key) = key {
                    self.indices.push((source, key, item));
                } else if let Some((head, child)) = shapes.variant(source)
                    && matches!(head.owner, Nominal::Struct { .. })
                {
                    equations.push_back((*child, item));
                    let actual = self
                        .variants
                        .entry(source)
                        .or_insert_with(|| (head.clone(), item))
                        .1;
                    self.flow(actual, item);
                } else {
                    self.folds.push((source, item));
                }
            }
            if equations.is_empty() {
                break;
            }
            shapes.close(equations, &self.spreads)?;
        }
        Some(())
    }

    // §6.2, Qualified.unique_exact. A missing implementation on a
    // closed receiver is an error even if the function is never used.
    // Only a concrete producer can close the demand, never an upper bound.
    pub(super) fn resolve_scalar_folds(&mut self) -> Option<bool> {
        if self.folds.is_empty() || !self.ports.iter().any(|p| p.lower != Bound::NEVER) {
            return Some(true);
        }
        let mut inputs: HashSet<_> = self.folds.iter().map(|&(_, item)| item).collect();
        self.interface(
            self.members.iter().chain(&self.projections).copied(),
            |id, pos| {
                if !pos {
                    inputs.insert(id);
                }
            },
        );
        for (source, item) in std::mem::take(&mut self.folds) {
            let mut lower = Bound::default();
            let mut open = false;
            visit(
                source,
                |i| &self.ports[i].before,
                |i| {
                    lower = lower.join(self.ports[i].lower);
                    open |= inputs.contains(&i) && !self.ports[i].annotated;
                },
            );
            if !open && lower == Bound::RANGE {
                if self.ports[item].arrow.is_some()
                    || self.products.contains_key(&item)
                    || self.lists.contains_key(&item)
                    || self.variants.contains_key(&item)
                {
                    return None;
                }
                self.ports[item].lower = self.ports[item].lower.join(Bound::scalar(Base::Int));
            } else if !open
                && lower != Bound::NEVER
                && !lower.range
                && !lower.scalars.contains(Base::Str)
            {
                // In this catalog the only scalar traversal is range.
                // Leave str to §3c.1's still unprojected string iterator.
                return Some(false);
            } else {
                self.folds.push((source, item));
            }
        }
        Some(true)
    }

    pub fn list(&mut self, center: Id, provided: bool) -> Id {
        let id = self.port();
        self.lists.insert(id, center);
        self.list_sites.insert(id, provided);
        id
    }

    pub fn pin_list(&mut self, id: Id, item: Bound, input: bool) {
        let center = self.literal(item);
        self.require(center, item);
        self.lists.insert(id, center);
        self.list_sites.insert(id, input);
    }
}

#[derive(Default)]
pub(super) struct Centers {
    parent: HashMap<Id, Id>,
}

impl Centers {
    fn root(&mut self, mut i: Id) -> Id {
        while let Some(&p) = self.parent.get(&i) {
            if let Some(&next) = self.parent.get(&p) {
                self.parent.insert(i, next);
            }
            i = p;
        }
        i
    }

    pub(super) fn align(
        &mut self,
        g: &mut Graph,
        from: Id,
        to: Id,
        element: Id,
        class: &mut Vec<Id>,
        original: usize,
    ) -> Option<()> {
        let item = match (g.lists.get(&from), g.lists.get(&to)) {
            (Some(&a), Some(&b)) => {
                let (x, y) = (self.root(a), self.root(b));
                if x != y {
                    self.parent.insert(x.max(y), x.min(y));
                    // ListFlow.invariant. Upper bounds travel backwards
                    // through both endpoints, even after reopening.
                    g.flow(x, y);
                    g.flow(y, x);
                }
                return Some(());
            }
            (Some(&a), None) | (None, Some(&a)) => a,
            (None, None) => {
                if class.len() >= original + TREE_LIMIT {
                    return None;
                }
                class.push(element);
                g.port()
            }
        };
        g.lists.insert(from, item);
        g.lists.insert(to, item);
        Some(())
    }

    pub(super) fn finish(mut self, g: &mut Graph) {
        if !self.parent.is_empty() {
            for item in g.lists.values_mut() {
                *item = self.root(*item);
            }
        }
    }
}
