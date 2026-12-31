//! One constructor model for all structural subqueries of a component.
//! ShapeEnvelope.same, below_join. Colours exclude incompatible heads.
//! They never supply a method, a value bound or a row by themselves.
use super::*;

mod reads;
pub(in super::super) mod support;
mod writes;
use reads::Reads;

// The first two forms belong to different points in the input
// stream. Only a prefix can cross the addition of default edges.
#[derive(Clone)]
pub(in super::super) enum ShapeWork {
    Closed(Envelope),
    // This model predates the writable Index obligations. It can
    // answer the cut, never the final graph without an extension.
    BeforeWrites(Envelope),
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
    writes_seeded: bool,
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
        shapes.begin_readers(g.pending.iter().copied())?;
        // Adding a list to a still suspended receiver could cause a
        // different ordering of reader waves, even with the same heads.
        let writes_seeded = g.indexed_writes.iter().all(|&(s, ..)| {
            let root = shapes.root(s);
            shapes.list(root).is_some()
        });
        let reads = Reads::close(g, &mut shapes)?;
        shapes.compress();
        shapes.acyclic()?;
        if !g.covers_queries(&shapes) {
            return None;
        }
        #[cfg(test)]
        tests::observe();
        Some(Self {
            shapes,
            reads,
            writes_seeded,
        })
    }

    // LiteralCuts.group. Literal reads also consider declared index
    // roles. That extra equation must already hold in this model.
    pub(super) fn covers_literals(&self, g: &Graph) -> bool {
        let shapes = &self.shapes;
        let root = |i| shapes.representative(i);
        if g.elements.iter().any(|(source, key, item)| {
            key.as_ref().is_some_and(|k| k.declaration.is_some())
                && shapes.list(*source).is_some_and(|c| root(c) != root(*item))
        }) {
            return false;
        }
        let clear = |i| shapes.unstructured(i) || shapes.list(i).is_some();
        let simple = g
            .variants
            .values()
            .all(|(h, i)| !g.option_head(h) || clear(*i))
            && g.ports.iter().enumerate().all(|(i, p)| {
                !(p.literal_center()
                    || p.branch_join()
                    || p.item_origin == ItemOrigin::Construction)
                    || clear(i)
            });
        // stored_items may add a replacement before comparing the
        // constructors. A cut can only see a list already in the model.
        // In the simple case all leaves may share one atomic colour.
        for &(center, _, rhs, old, _) in &g.indexed_writes {
            if old.is_none()
                && let Some(item) = shapes.list(center)
                && root(item) != root(rhs)
                && !(simple && shapes.unstructured(item) && shapes.unstructured(rhs))
            {
                return false;
            }
        }
        (simple || self.separate_origins(g)) && !g.open_option_branch()
    }

    // A homogeneous product may still carry a *particular* alternative
    // in a field. Every mark in supplied_items then has a branch in
    // the same class as a product field or an option payload. Compare
    // the colours of the whole graph, regardless of partial cut order.
    fn separate_origins(&self, g: &Graph) -> bool {
        let root = |i| self.shapes.representative(i);
        let joins: PortSet = g.covariant_joins.values().copied().map(root).collect();
        for (&i, fields) in &g.products {
            if product::tuple(fields)
                && !self
                    .shapes
                    .product(i)
                    .is_some_and(|whole| fields.len() == whole.len())
            {
                // Sparse positional demands can acquire additional keys.
                return false;
            }
            if !joins.is_empty() && fields.values().any(|&v| joins.contains(&root(v))) {
                return false;
            }
        }
        if joins.is_empty() {
            return true;
        }
        for (head, item) in g.variants.values() {
            if g.option_head(head) && joins.contains(&root(*item)) {
                return false;
            }
        }
        true
    }

    pub(super) fn install(&self, g: &mut Graph) -> &shape::Classes {
        self.reads.install(g);
        &self.shapes
    }
}

impl Graph {
    // LiteralCuts.empty_path. separate_recursive_rows can cut a
    // branch with no non-option inputs, including one with no inputs
    // at all. A second alias path may identify both ends at depth zero.
    // This also matters when the whole model has only simple centres.
    fn open_option_branch(&self) -> bool {
        if self.covariant_joins.is_empty()
            || self.option_owner.is_none()
            || !self
                .variants
                .iter()
                .any(|(&i, (h, _))| self.option_head(h) && self.enum_sites.get(&i) == Some(&true))
        {
            return false;
        }
        let mut candidates: PortSet = self
            .pending
            .iter()
            .filter_map(|&(s, t)| {
                (self.branch_join(s)
                    && self.leaf(s)
                    && (self.constructor_center(t) || self.free_leaf(t)))
                .then_some(s)
            })
            .collect();
        if !candidates.is_empty() {
            for &(s, t) in &self.pending {
                if self.branch_join(t) && self.option_payload(s).is_none() {
                    candidates.remove(&t);
                    if candidates.is_empty() {
                        break;
                    }
                }
            }
        }
        !candidates.is_empty()
    }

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
            .values()
            .filter_map(|&i| shapes.product(i).map(|_| shapes.representative(i)));
        let Some(first) = joins.next() else {
            return false;
        };
        let others: PortSet = joins.filter(|&j| j != first).collect();
        let mut overlap = false;
        self.visit_member_inputs(|input| {
            let root = shapes.representative(input);
            if (root == first || others.contains(&root)) && !self.has_product(input) {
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
                && (self.ports[t].literal_center() || !seen.insert(t))
        })
    }
}

#[cfg(test)]
mod tests;
