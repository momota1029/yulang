//! One constructor model for all structural subqueries of a component.
//! ShapeEnvelope.same, below_join. Colours exclude incompatible heads.
//! They never supply a method, a value bound or a row by themselves.
use super::*;

mod reads;
use reads::Reads;

// The first two forms belong to different points in the input
// stream. Only a prefix can cross the addition of default edges.
#[derive(Clone)]
pub(in super::super) enum ShapeWork {
    Closed(Envelope),
    Prefix(shape::Prefix),
    Separate,
}

impl ShapeWork {
    pub(super) fn plan(g: &Graph) -> Self {
        Envelope::build(g).map_or(Self::Separate, Self::Closed)
    }
}

#[derive(Clone)]
pub(in super::super) struct Envelope {
    shapes: shape::Classes,
    reads: Reads,
}

impl Envelope {
    pub(super) fn build(g: &Graph) -> Option<Self> {
        #[cfg(test)]
        if tests::DISABLED.get() {
            return None;
        }
        // A top field or spread can suppress a child equation. A dense
        // operator can rewrite the stream before the ordinary alignment.
        if g.has_top
            || !g.spreads.is_empty()
            || g.has_dense_operations()
            || !g.product_bounds.is_empty()
        {
            return None;
        }
        let mut shapes = g.initial_shapes();
        shapes.close_stream(g.pending.iter().copied(), &g.spreads)?;
        let reads = Reads::close(g, &mut shapes)?;
        if !g.covers_queries(&shapes) {
            return None;
        }
        #[cfg(test)]
        tests::observe();
        Some(Self { shapes, reads })
    }

    // In these positions no pair of probes can have incompatible
    // families. Keeping visible products and option payloads separate
    // also preserves the correlations of projected branch inputs.
    pub(super) fn covers_literals(&self, g: &Graph) -> bool {
        let clear = |i| self.shapes.unstructured(i) || self.shapes.list(i).is_some();
        !g.elements
            .iter()
            .any(|(_, key, _)| key.as_ref().is_some_and(|k| k.declaration.is_some()))
            && g.variants
                .values()
                .all(|(h, i)| !g.option_head(h) || clear(*i))
            && g.ports.iter().enumerate().all(|(i, p)| {
                !(p.literal_center || p.branch_join || p.item_origin == ItemOrigin::Construction)
                    || clear(i)
            })
    }

    pub(super) fn install(&self, g: &mut Graph) -> &shape::Classes {
        self.reads.install(g);
        &self.shapes
    }
}

impl Graph {
    fn covers_queries(&self, shapes: &shape::Classes) -> bool {
        // All equations of a query are justified in this model. A
        // delayed scalar edge can connect distinct free classes: give
        // every such class the same atomic colour for this check only.
        let mut delayed = false;
        for d in &self.defaults {
            if !d.thunk && d.missing.is_none() {
                delayed = true;
                if !shapes.unstructured(d.from) || !shapes.unstructured(d.to) {
                    return false;
                }
            }
        }
        // ShapeEnvelope.no_mixed. Separated bounds were excluded on
        // entry. Only a supplied structure on a delayed edge can now
        // refute equality independently of the full operand solution.
        for &(id, _, op) in &self.operators {
            // Append has invariant centers even in the operator probe.
            if !shapes.unstructured(id) && !(op == Arithmetic::Add && shapes.list(id).is_some()) {
                return false;
            }
            if op == Arithmetic::Eq && delayed {
                if self
                    .defaults
                    .iter()
                    .any(|d| !d.thunk && d.missing.is_none() && self.structured_value(d.from))
                {
                    return false;
                }
                delayed = false;
            }
        }
        // Nominal alternatives with unknown or structured parameters
        // can require separation even when the outer heads agree.
        if !self.variants.is_empty() && self.nominal_join(shapes) {
            return false;
        }
        self.ports
            .iter()
            .enumerate()
            .all(|(i, p)| p.lower == Bound::NEVER || shapes.unstructured(i))
            && !self.open_product_join(shapes)
    }

    // ShapeEnvelope.disjoint_join. Marks cross a cut only within
    // the same model class, except at delayed edges between leaves.
    // No such exception can reach a product. Anonymous callback inputs
    // outside the member spine do not seed marks.
    fn open_product_join(&self, shapes: &shape::Classes) -> bool {
        if self.members.is_empty() || self.products.is_empty() || self.covariant_joins.is_empty() {
            return false;
        }
        let mut joins = self
            .covariant_joins
            .iter()
            .filter_map(|&i| shapes.product(i).map(|_| shapes.representative(i)));
        let Some(first) = joins.next() else {
            return false;
        };
        let others: PortSet = joins.filter(|&j| j != first).collect();
        let mut overlap = false;
        self.visit_member_inputs(|input| {
            let root = shapes.representative(input);
            if (root == first || others.contains(&root)) && !self.products.contains_key(&input) {
                overlap = true;
            }
        });
        overlap
    }

    fn nominal_join(&self, shapes: &shape::Classes) -> bool {
        let mut seen = PortSet::default();
        self.pending.iter().any(|&(_, t)| {
            shapes.variant(t).is_some()
                && self.free_leaf(t)
                && (self.ports[t].literal_center || !seen.insert(t))
        })
    }
}

#[cfg(test)]
mod tests;
