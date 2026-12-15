//! §4.7b. A constructor on one incoming edge is a lower bound, not
//! evidence that a neighbouring input has the same constructor.
use super::*;

impl Graph {
    pub(super) fn split_join_bounds(&mut self) {
        if self.pending.len() < 2
            || !self
                .variants
                .values()
                .any(|(h, _)| matches!(h.owner, Nominal::Enum(_) | Nominal::MultiEnum(_)))
        {
            return;
        }
        let mut first = vec![None; self.ports.len()];
        let mut joins = HashSet::new();
        for &(s, t) in &self.pending {
            if *first[t].get_or_insert(s) != s && self.free_leaf(t) {
                joins.insert(t);
            }
        }
        if joins.is_empty() {
            return;
        }
        // Determine the shapes that hold independently of the join.
        // This includes connections through formal and actual arrows.
        let mut shapes = shape::Classes::new(
            self.ports.iter().map(|p| p.arrow),
            &self.products,
            &self.lists,
            &self.variants,
        );
        let rest = self
            .pending
            .iter()
            .copied()
            .filter(|(_, t)| !joins.contains(t))
            .collect();
        if shapes.close(rest, &self.spreads).is_none() {
            // Preserve the original obligations for the diagnostic pass.
            return;
        }
        let root = |id| shapes.representative(id);

        let mut outgoing = vec![Vec::new(); self.ports.len()];
        let mut incoming = vec![Vec::new(); self.ports.len()];
        for &(s, t) in &self.pending {
            if joins.contains(&t) {
                let (s, t) = (root(s), root(t));
                incoming[t].push(s);
                outgoing[s].push(t);
            }
        }
        // A demand constrains every incoming branch, transitively. In
        // contrast, a producer cannot require anything of its siblings.
        let mut demanded = HashSet::new();
        let mut work: Vec<_> = self
            .ports
            .iter()
            .enumerate()
            .filter(|(i, p)| p.upper.is_some() || !self.leaf(*i))
            .map(|(i, _)| root(i))
            .collect();
        while let Some(t) = work.pop() {
            if demanded.insert(t) {
                work.extend_from_slice(&incoming[t]);
            }
        }
        // Width, invariant lists and function joins retain their own
        // decomposition unless they participate in a nominal union.
        let mut nominal = HashSet::new();
        work.extend(
            self.variants
                .iter()
                .filter(|(_, (h, _))| matches!(h.owner, Nominal::Enum(_) | Nominal::MultiEnum(_)))
                .map(|(&s, _)| root(s)),
        );
        while let Some(t) = work.pop() {
            if nominal.insert(t) {
                work.extend_from_slice(&outgoing[t]);
            }
        }
        // A common head with atomic parameters can be decomposed
        // immediately. Keep it available to companion lookup. A
        // structured parameter can itself be the other alternative
        // (x | just x), so it needs a separate directed projection.
        let atomic = |v| {
            shapes.variant(v).is_none()
                && shapes.arrow(v).is_none()
                && shapes.product(v).is_none()
                && shapes.list(v).is_none()
        };
        let mut common = HashSet::new();
        nominal.retain(|&t| {
            let mut owner = None;
            let separate = incoming[t].iter().any(|&s| {
                let Some((head, child)) = shapes.variant(s) else {
                    return true;
                };
                if *owner.get_or_insert(head.owner) != head.owner {
                    return true;
                }
                match head.owner {
                    Nominal::Enum(_) => !atomic(*child),
                    Nominal::MultiEnum(_) => !shapes
                        .product(*child)
                        .is_some_and(|fields| fields.values().all(|&v| atomic(v))),
                    _ => true,
                }
            });
            if !separate && owner.is_some() {
                common.insert(t);
            }
            separate
        });
        self.pending.retain(|&(s, t)| {
            if joins.contains(&t)
                && !demanded.contains(&root(t))
                && nominal.contains(&root(t))
                && (common.contains(&root(s))
                    || shapes.variant(s).is_some()
                    || shapes.arrow(s).is_some()
                    || shapes.product(s).is_some()
                    || shapes.list(s).is_some())
            {
                self.product_bounds.entry(t).or_default().push(s);
                return false;
            }
            true
        });
    }
}

// Project the join of covariant constructors slot by slot. Reuse
// the actual parameter identities, including shared effect variables.
impl Ty {
    pub(super) fn join(parts: Vec<Self>) -> Self {
        let mut out = Vec::new();
        let mut index = HashMap::<Nominal, usize>::new();
        let mut vars = Vec::new();
        let mut bound = Bound::NEVER;
        for part in parts {
            match part {
                Ty::Output(ids, b) => {
                    vars.extend(ids);
                    bound = bound.join(b);
                }
                Ty::Enum(head, item)
                    if matches!(head.owner, Nominal::Enum(_) | Nominal::MultiEnum(_)) =>
                {
                    let i = *index.entry(head.owner).or_insert(out.len());
                    if let Some(Ty::Enum(_, previous)) = out.get_mut(i) {
                        match (head.owner, previous.as_mut(), *item) {
                            (
                                Nominal::MultiEnum(_),
                                Ty::Product(left, _),
                                Ty::Product(right, _),
                            ) => {
                                for (key, ty) in right {
                                    left.get_mut(&key).unwrap().join_with(ty);
                                }
                            }
                            (_, left, right) => left.join_with(right),
                        }
                    } else {
                        out.push(Ty::Enum(head, item));
                    }
                }
                item => out.push(item),
            }
        }
        if !vars.is_empty() || bound != Bound::NEVER || out.is_empty() {
            vars.sort_unstable();
            vars.dedup();
            out.insert(0, Ty::Output(vars, bound));
        }
        if out.len() == 1 {
            out.pop().unwrap()
        } else {
            Ty::Union(out)
        }
    }

    fn join_with(&mut self, rhs: Ty) {
        let mut parts = match std::mem::replace(self, Ty::Output(vec![], Bound::NEVER)) {
            Ty::Union(parts) => parts,
            left => vec![left],
        };
        match rhs {
            Ty::Union(more) => parts.extend(more),
            right => parts.push(right),
        }
        *self = Self::join(parts);
    }
}
