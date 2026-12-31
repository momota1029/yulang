//! One constructor model for all structural subqueries of a component.
//! ShapeEnvelope.same, below_join. Colours exclude incompatible heads.
//! They never supply a method, a value bound or a row by themselves.
use super::*;

mod reads;
use reads::Reads;

pub(super) struct Envelope {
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
        tests::observe(g, &shapes);
        Some(Self { shapes, reads })
    }

    pub(super) fn install(self, g: &mut Graph) -> shape::Classes {
        self.reads.install(g);
        self.shapes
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
        // An equality can reopen separated alternatives. For an append,
        // the absence of a scalar lower on its class rules out mixed
        // inputs. Other structured operands need their own dictionary.
        for &(id, _, op) in &self.operators {
            if op == Arithmetic::Eq && delayed
                || !shapes.unstructured(id) && !(op == Arithmetic::Add && shapes.list(id).is_some())
            {
                return false;
            }
        }
        // Nominal alternatives with unknown or structured parameters
        // can require separation even when the outer heads agree.
        if !self.variants.is_empty() && self.nominal_join(shapes) {
            return false;
        }
        let product_join = self
            .covariant_joins
            .iter()
            .any(|&i| shapes.product(i).is_some());
        for (i, p) in self.ports.iter().enumerate() {
            if p.lower != Bound::NEVER && !shapes.unstructured(i) {
                return false;
            }
            // A branch returning an open parameter alongside a product
            // keeps both sources. Include all arrow inputs conservatively.
            if product_join
                && let Some(a) = p.arrow
                && shapes.product(a.input).is_some()
                && !self.products.contains_key(&a.input)
            {
                return false;
            }
        }
        true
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
