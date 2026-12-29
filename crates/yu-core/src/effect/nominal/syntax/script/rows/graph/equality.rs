//! §6.2. Follow only the actual argument ports of the chosen Eq
//! instance. Shape closure selects the receiver before scalar solving.
use super::*;

impl Graph {
    pub(in super::super) fn option_head(&self, head: &Head) -> bool {
        matches!(head.owner, Nominal::Enum(id) if self.option_owner == Some(id))
    }

    // §4.7b and §6.2. Joins and stored schemes can retain structured
    // lower bounds instead of ordinary edges. Reconnect just the ones
    // needed by an Eq demand, including indexed and nested arguments.
    // Other consumers retain the original directed union.
    pub(super) fn equality_bounds(
        &mut self,
        shapes: &mut shape::Classes,
        carriers: &[Option<Arithmetic>],
    ) -> Option<()> {
        if self.product_bounds.is_empty() {
            return Some(());
        }
        let root = |i| shapes.representative(i);
        let mut incoming = PortMap::<Vec<Id>>::default();
        for &(source, target) in &self.pending {
            if carriers[target] == Some(Arithmetic::Eq) {
                incoming.entry(root(target)).or_default().push(root(source));
            }
        }
        for (source, key, item) in &self.elements {
            if key.as_ref().is_none_or(|k| k.declaration.is_none())
                && let Some(child) = shapes.list(*source)
            {
                incoming.entry(root(*item)).or_default().push(root(child));
            }
        }
        let mut lower = PortMap::<Vec<Id>>::default();
        for &id in self.product_bounds.keys() {
            lower.entry(root(id)).or_default().push(id);
        }
        let start = self.pending.len();
        let mut todo: Vec<_> = self
            .operators
            .iter()
            .filter_map(|&(id, _, op)| (op == Arithmetic::Eq).then_some(root(id)))
            .collect();
        let mut seen = PortSet::default();
        while let Some(id) = todo.pop() {
            if !seen.insert(id) {
                continue;
            }
            if let Some(inputs) = incoming.remove(&id) {
                todo.extend(inputs);
            }
            for target in lower.remove(&id).into_iter().flatten() {
                if self.product_bounds[&target].iter().all(|&s| {
                    shapes.list(s).is_some()
                        || shapes
                            .variant(s)
                            .is_some_and(|(h, _)| self.equality_head(h))
                }) {
                    for source in self.product_bounds.remove(&target)? {
                        todo.push(root(source));
                        self.flow(source, target);
                    }
                }
            }
            self.equality_arguments(shapes, id, |child| todo.push(root(child)));
        }
        if self.pending.len() > start {
            shapes.close_stream(self.pending.range(start..).copied(), &self.spreads)?;
        }
        Some(())
    }

    // Use the declared prerequisites even when the comparison of a
    // nominal owner deliberately ignores some of its parameters.
    fn equality_arguments(&self, shapes: &shape::Classes, id: Id, mut visit: impl FnMut(Id)) {
        if let Some(item) = shapes.list(id) {
            visit(item);
        } else if let Some((head, item)) = shapes.variant(id) {
            if self.option_head(head) {
                visit(*item);
            } else if let Some(needs) = head.layout.as_ref().and_then(|l| l.equality_needs.as_ref())
                && let Some(args) = shapes.product(*item)
            {
                for &index in needs {
                    if let Some(&child) = args.get(&Field::Index(index)) {
                        visit(child);
                    }
                }
            }
        }
    }

    fn equality_head(&self, head: &Head) -> bool {
        self.option_head(head)
            || head
                .layout
                .as_ref()
                .is_some_and(|l| l.equality_needs.is_some())
    }

    // §6.2. A selected structural dictionary connects both operands to
    // a single receiver. Let normal shape closure link the list centers
    // and constructor parameters, including any deeper constructors.
    pub(super) fn select_equality(
        &mut self,
        shapes: &shape::Classes,
        carriers: &mut [Option<Arithmetic>],
    ) {
        for &(source, target) in &self.pending {
            if carriers[target] != Some(Arithmetic::Eq) {
                continue;
            }
            match shapes.head(source) {
                shape::Shape::List(_) => {
                    self.containers.entry(target).or_insert(Container::List);
                }
                shape::Shape::Variant((head, _)) if self.equality_head(head) => (),
                _ => continue,
            }
            carriers[target] = None;
        }
    }

    // A site always has a corresponding materialized head. A rejected
    // shape equation may leave even the outer receiver without one.
    pub(super) fn equality_sites(&mut self, shapes: &shape::Classes) {
        for &(id, _, op) in &self.operators {
            if op == Arithmetic::Eq {
                if self.lists.contains_key(&id) {
                    self.list_sites.entry(id).or_insert(false);
                } else if self.variants.contains_key(&id) {
                    self.enum_sites.entry(id).or_insert(false);
                }
            }
        }
        // Capture the demands themselves. A value containing a list
        // supplies a lower bound, but does not fix the type of a weak
        // sibling unless a consumer actually needs that shape.
        if !self.shared.values.is_empty() && (!self.lists.is_empty() || !self.variants.is_empty()) {
            // Equality and an established annotation constrain every
            // child. A use of opt _ demands only the option head.
            let mut recursive = self.equality_path(shapes);
            let mut heads = PortSet::default();
            for (&id, &provided) in self.list_sites.iter().chain(&self.enum_sites) {
                if !provided && id < shapes.len() {
                    if self
                        .lists
                        .get(&id)
                        .is_some_and(|&it| self.ports[it].item_origin == ItemOrigin::Declaration)
                        || self.ports[id].item_origin == ItemOrigin::Declaration
                    {
                        recursive.insert(shapes.representative(id));
                    } else {
                        heads.insert(shapes.representative(id));
                    }
                }
            }
            for (&key, &id) in &self.shared.values {
                let root = shapes.representative(id);
                if recursive.contains(&root) {
                    self.shared.demanded.insert(key);
                } else if heads.contains(&root) {
                    self.shared.heads.insert(key);
                }
            }
        }
    }

    // A mixed shape can normally be a union outside this projection.
    // A selected equality needs a single dictionary along its argument
    // path, including uses of the same weak center in later statements.
    fn equality_path(&self, shapes: &shape::Classes) -> PortSet {
        let mut todo: Vec<_> = self
            .operators
            .iter()
            .filter_map(|&(id, _, op)| (op == Arithmetic::Eq).then_some(id))
            .collect();
        todo.extend(
            self.shared
                .demanded
                .iter()
                .map(|slot| self.shared.values[slot]),
        );
        let mut seen = PortSet::default();
        while let Some(id) = todo.pop() {
            let id = shapes.representative(id);
            if seen.insert(id) {
                self.equality_arguments(shapes, id, |child| todo.push(child));
            }
        }
        seen
    }

    pub(super) fn collection_conflict(
        &self,
        shapes: &shape::Classes,
        expanded: Option<&[Id]>,
    ) -> bool {
        let mut path = self.equality_path(shapes);
        for slot in &self.shared.heads {
            path.insert(shapes.representative(self.shared.values[slot]));
        }
        let Some(extra) = expanded else {
            return path
                .iter()
                .any(|&id| matches!(shapes.head(id), shape::Shape::Conflict));
        };
        !path.is_empty()
            && self.ports.iter().enumerate().any(|(i, p)| {
                if p.lower == Bound::default() && p.upper.is_none() {
                    return false;
                }
                let original = if i < shapes.len() {
                    i
                } else {
                    extra[i - shapes.len()]
                };
                let id = shapes.representative(original);
                path.contains(&id)
                    && matches!(
                        shapes.head(id),
                        shape::Shape::List(_) | shape::Shape::Variant(_)
                    )
            })
    }

    // Only the actual argument ports of the closed receiver can supply
    // premises. In particular nil and [] supply no scalar lower bound.
    // An open leaf remains an ordinary Eq requirement for generalization.
    pub(super) fn expand_equality(&mut self) -> bool {
        if !self
            .operators
            .iter()
            .any(|&(i, _, op)| op == Arithmetic::Eq && !self.leaf(i))
        {
            return true;
        }
        let mut done = PortSet::default();
        let mut active = PortSet::default();
        let mut todo = Vec::new();
        for (root, out, op) in std::mem::take(&mut self.operators) {
            if op != Arithmetic::Eq || self.leaf(root) {
                self.operators.push((root, out, op));
                continue;
            }
            todo.push((root, false));
            while let Some((id, exit)) = todo.pop() {
                if exit {
                    active.remove(&id);
                    done.insert(id);
                    continue;
                }
                if done.contains(&id) {
                    continue;
                }
                if !active.insert(id) {
                    // A cycle cannot be its own dictionary witness.
                    return false;
                }
                todo.push((id, true));
                if let Some(&child) = self.lists.get(&id) {
                    if self.family(id).numeric() {
                        return false;
                    }
                    todo.push((child, false));
                } else if let Some((head, item)) = self.variants.get(&id) {
                    if self.option_head(head) {
                        todo.push((*item, false));
                        continue;
                    }
                    let Some(needs) = head.layout.as_ref().and_then(|l| l.equality_needs.as_ref())
                    else {
                        return false;
                    };
                    for &index in needs.iter().rev() {
                        let Some(&key) = self
                            .products
                            .get(item)
                            .and_then(|args| args.get(&Field::Index(index)))
                        else {
                            return false;
                        };
                        todo.push((key, false));
                    }
                } else if self.leaf(id) {
                    self.request(id, id, Arithmetic::Eq);
                } else {
                    return false;
                }
            }
        }
        true
    }
}
