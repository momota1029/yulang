//! §4.7, §6.5. Literal elements flow into a fresh center. Transferring
//! an existing list links centers in both directions. Only real value
//! edges identify centers, never the shared skeleton of a hidden field.
use super::*;

impl Graph {
    // A for loop gives no evidence for the receiver's constructor.
    // Use the list implementation only after the shape is known. A
    // resolved item can itself determine the next loop's receiver.
    pub(super) fn resolve_folds(&mut self, shapes: &mut shape::Classes) -> Option<()> {
        while !self.folds.is_empty() && !self.lists.is_empty() {
            let mut equations = VecDeque::new();
            let mut open = Vec::new();
            for (source, item) in std::mem::take(&mut self.folds) {
                if let Some(element) = shapes.list(source) {
                    equations.push_back((element, item));
                    // The skeleton only determines the shape. Attach
                    // the demand at this particular receiver, so width
                    // and value flow select its own actual center.
                    let center = *self.lists.entry(source).or_insert(item);
                    self.flow(center, item);
                } else {
                    open.push((source, item));
                }
            }
            self.folds = open;
            if equations.is_empty() {
                break;
            }
            shapes.close(equations, &self.spreads)?;
        }
        Some(())
    }

    // std::data::range implements Fold with item = int. Only use a
    // concrete producer, never a shared skeleton or an expected type.
    pub(super) fn resolve_ranges(&mut self) -> Option<()> {
        if self.folds.is_empty() || !self.ports.iter().any(|p| p.lower.range) {
            return Some(());
        }
        let mut inputs: HashSet<_> = self.folds.iter().map(|&(_, item)| item).collect();
        self.interface(self.members.iter().copied(), |id, pos| {
            if !pos {
                inputs.insert(id);
            }
        });
        for (source, item) in std::mem::take(&mut self.folds) {
            let mut lower = Bound::default();
            let mut open = false;
            visit(
                source,
                |i| &self.ports[i].before,
                |i| {
                    lower = lower.join(self.ports[i].lower);
                    open |= inputs.contains(&i);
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
            } else {
                self.folds.push((source, item));
            }
        }
        Some(())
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
