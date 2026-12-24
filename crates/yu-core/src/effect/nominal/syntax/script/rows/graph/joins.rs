//! §4.7b. A constructor on one incoming edge is a lower bound, not
//! evidence that a neighbouring input has the same constructor.
use super::*;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Heads {
    Empty,
    One(Nominal),
    Mixed,
}

impl Heads {
    fn include(&mut self, other: Self) -> bool {
        if *self == other || other == Self::Empty || *self == Self::Mixed {
            return false;
        }
        *self = if *self == Self::Empty {
            other
        } else {
            Self::Mixed
        };
        true
    }
}

fn is_enum(head: &Head) -> bool {
    matches!(head.owner, Nominal::Enum(_) | Nominal::MultiEnum(_))
}

impl Graph {
    pub(super) fn has_enum_heads(&self) -> bool {
        self.variants.values().any(|(head, _)| is_enum(head))
    }

    pub(super) fn split_join_bounds(&mut self) {
        if self.pending.len() < 2 || !self.has_enum_heads() {
            return;
        }
        // Edges and their representatives use the original dense port
        // numbers throughout this pass. No new ports are materialized.
        let mut first = vec![Id::MAX; self.ports.len()];
        let mut joins = vec![false; self.ports.len()];
        let mut any = false;
        for &(s, t) in &self.pending {
            if first[t] == Id::MAX {
                first[t] = s;
            } else if first[t] != s && !joins[t] && self.free_leaf(t) {
                joins[t] = true;
                any = true;
            }
        }
        if !any {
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
        let rest = self.pending.iter().copied().filter(|(_, t)| !joins[*t]);
        if shapes.close_stream(rest, &self.spreads).is_none() {
            // Preserve the original obligations for the diagnostic pass.
            return;
        }
        // Every enum seed is itself demanded. A nominal lower bound
        // can reach an undemanded join only by a first edge out of a
        // seed class. Check after closure: even an unannotated source
        // can acquire its head through an arrow's child equations.
        if !self
            .pending
            .iter()
            .any(|&(s, t)| joins[t] && shapes.variant(s).is_some_and(|(head, _)| is_enum(head)))
        {
            return;
        }
        let root = |id| shapes.representative(id);

        let mut outgoing = vec![Vec::new(); self.ports.len()];
        let mut incoming = vec![Vec::new(); self.ports.len()];
        for &(s, t) in &self.pending {
            if joins[t] {
                let (s, t) = (root(s), root(t));
                incoming[t].push(s);
                outgoing[s].push(t);
            }
        }
        // A demand constrains every incoming branch, transitively. In
        // contrast, a producer cannot require anything of its siblings.
        let mut demanded = vec![false; self.ports.len()];
        let mut work: Vec<_> = self
            .ports
            .iter()
            .enumerate()
            .filter(|(i, p)| p.upper.is_some() || !self.leaf(*i))
            .map(|(i, _)| root(i))
            .collect();
        while let Some(t) = work.pop() {
            if !demanded[t] {
                demanded[t] = true;
                work.extend_from_slice(&incoming[t]);
            }
        }
        // Width, invariant lists and function joins retain their own
        // decomposition unless they participate in a nominal union.
        let mut nominal = vec![false; self.ports.len()];
        work.extend(
            self.variants
                .iter()
                .filter(|(_, (head, _))| is_enum(head))
                .map(|(&s, _)| root(s)),
        );
        while let Some(t) = work.pop() {
            if !nominal[t] {
                nominal[t] = true;
                work.extend_from_slice(&outgoing[t]);
            }
        }
        // A common head with atomic parameters can be decomposed
        // immediately. Keep it available to companion lookup. A
        // structured parameter can itself be the other alternative
        // (x | just x), so it needs a separate directed projection.
        let atomic = |v| matches!(shapes.head(v), shape::Shape::Unknown);
        // Propagate the common head through nested and recursive
        // joins. A back edge by itself supplies no extra alternative.
        let mut lower = vec![Heads::Empty; self.ports.len()];
        for (i, p) in self.ports.iter().enumerate() {
            let t = root(i);
            if !outgoing[t].is_empty() {
                let head = match shapes.variant(i) {
                    Some((head, item)) => match head.owner {
                        Nominal::Enum(_) if atomic(*item) => Heads::One(head.owner),
                        // A closed sum has no parameters to join. Its empty
                        // parameter product can itself come from a join.
                        Nominal::MultiEnum(_)
                            if head.layout.as_ref().is_some_and(|l| l.arity == 0) =>
                        {
                            Heads::One(head.owner)
                        }
                        Nominal::MultiEnum(_)
                            if shapes
                                .product(*item)
                                .is_some_and(|fields| fields.values().all(|&v| atomic(v))) =>
                        {
                            Heads::One(head.owner)
                        }
                        _ => Heads::Mixed,
                    },
                    None if !incoming[t].is_empty() && atomic(i) && p.lower == Bound::NEVER => {
                        continue;
                    }
                    None => Heads::Mixed,
                };
                if lower[t].include(head) {
                    work.push(t);
                }
            }
        }
        while let Some(s) = work.pop() {
            let head = lower[s];
            for &t in &outgoing[s] {
                if lower[t].include(head) {
                    work.push(t);
                }
            }
        }
        self.pending.retain(|&(s, t)| {
            if joins[t]
                && !demanded[root(t)]
                && nominal[root(t)]
                && !matches!(lower[root(t)], Heads::One(_))
                && (matches!(lower[root(s)], Heads::One(_)) || !atomic(s))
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
                // A variable head is shared by its saturated occurrences.
                // Joining their slots independently can select one head
                // from a different alternative. Keep each application
                // intact until there is a common demand (§4.2).
                Ty::Enum(head, item)
                    if matches!(item.as_ref(), Ty::Product(_, layout)
                        if layout.enum_parameters.is_some()) =>
                {
                    out.push(Ty::Enum(head, item));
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
