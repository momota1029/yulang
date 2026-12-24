//! §6.2. Follow only the actual argument ports of the chosen Eq
//! instance. Shape closure selects the receiver before scalar solving.
use super::*;

impl Graph {
    pub(super) fn option_head(&self, head: &Head) -> bool {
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
            if let Some(item) = shapes.list(id) {
                todo.push(root(item));
            } else if let Some((head, item)) = shapes.variant(id) {
                if self.option_head(head) {
                    todo.push(root(*item));
                } else if let Some(needs) =
                    head.layout.as_ref().and_then(|l| l.equality_needs.as_ref())
                    && let Some(args) = shapes.product(*item)
                {
                    todo.extend(
                        needs
                            .iter()
                            .filter_map(|&i| args.get(&Field::Index(i)).copied().map(root)),
                    );
                }
            }
        }
        if self.pending.len() > start {
            shapes.close_stream(self.pending.range(start..).copied(), &self.spreads)?;
        }
        Some(())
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
                    self.list_sites.entry(target).or_insert(false);
                    self.containers.entry(target).or_insert(Container::List);
                }
                shape::Shape::Variant((head, _)) if self.equality_head(head) => {
                    self.enum_sites.entry(target).or_insert(false);
                }
                _ => continue,
            }
            carriers[target] = None;
        }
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
