//! WriteCut. Decide a whole group on the independent graph. Extend
//! the constructor congruence only with leaf equations and fresh
//! views of existing lists. Keep directional value and row edges.
use super::*;

impl Graph {
    pub(in super::super) fn solve_writes(
        &mut self,
        prefix: Option<&mut ShapeWork>,
    ) -> Option<bool> {
        let model = match prefix {
            Some(slot) => match std::mem::replace(slot, ShapeWork::Separate) {
                ShapeWork::BeforeWrites(m) => Some(m),
                _ => None,
            },
            None if self.casts.is_none()
                && self.families.is_none()
                && !self.list_heads.is_empty() =>
            {
                Envelope::build(self)
            }
            _ => None,
        };
        let mut cut = None;
        if let Some(m) = model {
            if m.independent_writes(self) {
                if self.try_sequence_writes(m).is_some() {
                    return Some(true);
                }
            } else {
                // The cut itself has the old equations, heads and reads.
                // Dropping operators only removes queries on the model.
                cut = Some(ShapeWork::Closed(m));
            }
        }
        if !self.resolve_writes(cut.as_mut())? {
            return Some(false);
        }
        self.solve_after_writes(None)
    }

    pub(in super::super) fn write_receiver(&mut self, source: Id, item: Id, plain: bool) -> Id {
        let demand = self.indexed_sequence(item);
        self.ports[demand].set_explicit_item_reads_only(plain);
        self.flow(source, demand);
        demand
    }

    fn try_sequence_writes(&mut self, mut m: Envelope) -> Option<()> {
        let mut trial = self.snapshot();
        let writes = std::mem::take(&mut trial.indexed_writes);
        let first = trial.logical_id(trial.ports.len());
        // Reserve slack for an independent alignment that can create
        // one extra open item per write before a list witness arrives.
        let slack = writes.len();
        m.shapes = m
            .shapes
            .with_writes(writes.into_iter().map(|(s, k, rhs, old, _)| {
                trial.require(k, Bound::scalar(Base::Int));
                let item = old.unwrap_or_else(|| trial.port());
                let demand = trial.write_receiver(s, item, old.is_none());
                trial.flow(rhs, item);
                (s, demand, item, rhs)
            }))?;
        debug_assert_eq!(m.shapes.len(), trial.ports.len());
        if trial.may_meet_option_inputs()
            || !trial.solve_after_writes(Some(&mut ShapeWork::Closed(m)))?
            || trial.logical_id(trial.ports.len()).saturating_sub(first) + slack >= TREE_LIMIT
        {
            return None;
        }
        #[cfg(test)]
        {
            let mut prior = self.snapshot();
            assert_eq!(prior.resolve_writes(None), Some(true));
            assert_eq!(prior.solve_after_writes(None), Some(true));
            tests::same_graph(&trial, &prior);
            tests::WRITES.update(|n| n + slack);
        }
        *self = trial;
        Some(())
    }
}

impl Envelope {
    pub(super) fn independent_writes(&self, g: &Graph) -> bool {
        let model = &self.shapes;
        if !self.writes_seeded
            || g.casts.is_some()
            || g.families.is_some()
            || g.may_meet_option_inputs()
            // In the independent cut there are no operators. A list
            // append in the continuation can change a sequence seed.
            || g.operators.iter().any(|&(_, out, _)| !model.unstructured(out))
            || g.indexed_writes.iter().any(|&(s, k, rhs, old, _)| {
                !model.list(s).is_some_and(|a| model.unstructured(a))
                    || !model.unstructured(k)
                    || !model.unstructured(rhs)
                    || old.is_some_and(|o| !model.unstructured(o))
            })
        {
            return false;
        }
        let root = |id| model.representative(id);
        // A previously decomposed edge or hidden reference equality
        // could bring in an extra scalar from outside a colour.
        if g.before.edges().any(|(s, t)| root(s) != root(t))
            || g.variants.values().any(|(head, i)| {
                head.owner == Nominal::Reference
                    && !matches!(model.head(*i), shape::Shape::Arrow(x,y) if root(x) == root(y))
            })
        {
            return false;
        }
        // Envelope already excludes all scalar lowers at constructors.
        // Exclude scalar caps there too, so no receiver can be text.
        // A range must have an original source in the key's colour.
        let mut ranges = PortSet::default();
        for (i, p) in g.ports.iter().enumerate() {
            if p.upper.is_some() && !model.unstructured(i) {
                return false;
            }
            if p.lower.range || p.upper.is_some_and(|u| u.range) {
                ranges.insert(root(i));
            }
        }
        !g.indexed_writes
            .iter()
            .any(|&(_, k, ..)| ranges.contains(&root(k)))
    }
}
