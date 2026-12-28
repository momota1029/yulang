//! A cut and its continuation can share the aligned products when
//! every new equation connects unstructured classes. Both value
//! solves still run, with independent rows, bounds and diagnostics.
use super::*;

pub(super) struct Cut {
    ports: usize,
    leaves: bool,
}

impl Cut {
    pub(super) fn observe(&mut self, g: &Graph, shapes: &shape::Classes) {
        // resolve_elements may rebuild the skeleton for a compound Fold
        // result. Otherwise it only adds equations. Two final leaves were
        // also leaves before any child equations or element demands.
        self.leaves = self.ports == g.ports.len()
            && g.product_bounds.is_empty()
            && g.defaults
                .iter()
                .all(|d| shapes.unstructured(d.from) && shapes.unstructured(d.to));
    }
}

impl Graph {
    pub(in super::super) fn solve_cut(
        &mut self,
        prefix: Option<&mut shape::Prefix>,
        aligned: &mut Option<(usize, Self)>,
    ) -> Option<bool> {
        // Keep phases that can rewrite the initial stream, observe
        // class identity or require another closure on the ordinary
        // path. Conditional presence still needs the open template.
        if prefix.is_some()
            || !self.indexed_writes.is_empty()
            || self.casts.is_some()
            || self.has_top
            || self.families.is_some()
            || !self.spreads.is_empty()
            || !self.shared.values.is_empty()
            || !self.product_bounds.is_empty()
            || self.has_dense_operations()
            || self.defaults.iter().any(|d| d.thunk || d.missing.is_some())
        {
            return self.solve_inner(prefix);
        }
        let initial = self.pending.len();
        let mut width = width::Width::new(self);
        let mut cut = Cut {
            ports: self.ports.len(),
            leaves: false,
        };
        if !self.align_with_cut(&mut width, None, Some(&mut cut))? || !width.finish(self) {
            return Some(false);
        }
        // With product inputs, Width runs even without defaults. With
        // no structural lower bounds it never walks scalar predecessors.
        if cut.leaves && !self.product_inputs.is_empty() && self.product_bounds.is_empty() {
            *aligned = Some((initial, self.snapshot()));
        }
        self.finish_values()
    }

    pub(in super::super) fn solve_continuation(
        &mut self,
        open: Self,
        prefix: Option<&mut shape::Prefix>,
        aligned: Option<(usize, Self)>,
    ) -> Option<bool> {
        self.defaults.clear();
        // {..r, child: s} has lower bound r.child | s. A product
        // lower alone cannot turn the optional input into a product.
        let initial = self.pending.len();
        let reads = open.default_reads(&self.tuple_reads);
        // Preserve a concrete conflict if the continuation cannot
        // align the shapes, even in an uncalled definition.
        let conflict = open.defaults.iter().any(|link| open.tuple_conflict(link));
        for link in &open.defaults {
            self.include_default(&open, link, &reads);
        }
        if open.defaults.iter().any(|d| d.missing.is_some()) {
            self.template = Some(Box::new(open));
        }
        let result = if let Some((count, aligned)) = aligned
            && self.resume_defaults(count, aligned)
        {
            self.finish_values()
        } else if self.pending.len() != initial {
            self.solve_linked_bounds(prefix)
        } else {
            self.solve_inner(prefix)
        };
        result.or_else(|| conflict.then_some(false))
    }

    fn tuple_conflict(&self, d: &Choice<Id>) -> bool {
        if d.thunk || d.missing.is_some() {
            return false;
        }
        let Some(fields) = self.products.get(&d.from) else {
            return false;
        };
        // A scalar demand such as n+1 or a tuple pattern of another
        // arity cannot accept this alternative. An unconstrained input
        // must stay open until its actual producers are known.
        let incompatible = self.ports[d.to].upper.is_some()
            || (self.required.contains_key(&d.to)
                && self
                    .products
                    .get(&d.to)
                    .is_some_and(|target| product::tuple(target) && fields.len() != target.len()));
        incompatible && product::tuple(fields) && self.known_record_sources(d.from)
    }

    // An enclosing default can expose a demand on a nested alternative
    // after the cut. Replay the newly demanded edges from the original
    // graph, before width erasure. Each retry removes at least one
    // deferred target. Unrelated alternatives remain separate.
    fn solve_linked_bounds(&mut self, mut prefix: Option<&mut shape::Prefix>) -> Option<bool> {
        while !self.product_bounds.is_empty() {
            let mut trial = self.snapshot();
            let result = trial.solve_inner(prefix.take());
            if result.is_none() {
                let demanded = self
                    .product_bounds
                    .keys()
                    .copied()
                    .filter(|&to| !trial.free_leaf(to))
                    .collect::<Vec<_>>();
                if !demanded.is_empty() {
                    for to in demanded {
                        for from in self.product_bounds.remove(&to).unwrap() {
                            self.flow(from, to);
                        }
                    }
                    continue;
                }
            }
            *self = trial;
            return result;
        }
        self.solve_inner(prefix)
    }

    fn resume_defaults(&mut self, initial: usize, mut aligned: Self) -> bool {
        // The open solve can still discover heads during projection.
        // Check the actual suffix emitted by include_default.
        if !self.product_bounds.is_empty()
            || self.template.is_some()
            || !self.pending.range(initial..).copied().eq(aligned
                .defaults
                .iter()
                .filter(|d| d.from != d.to)
                .map(|d| (d.from, d.to)))
        {
            return false;
        }
        // An extra leaf equation generates no child and changes no
        // structural head, even in the operator probe (a subset of
        // these equations). Do not add direct carrier inputs: they
        // also participate in the mixed list/scalar test.
        #[derive(Clone, Copy, PartialEq)]
        enum Order {
            Child,
            Initial,
            Decline,
        }
        let mut order = vec![Order::Child; self.ports.len()];
        for &(_, t) in self.pending.range(..initial) {
            order[t] = Order::Initial;
        }
        for &(i, _, _) in &self.operators {
            order[i] = Order::Decline;
        }
        // Initial edges precede defaults, generated equations follow.
        // A longer row or a second addition needs ordinary FIFO replay.
        for &(s, t) in self.pending.range(initial..) {
            let before = &mut aligned.ports[t].before;
            if order[t] == Order::Decline || !self.ports[t].before.is_empty() || before.len() > 1 {
                return false;
            }
            if before.first() != Some(&s) {
                if order[t] == Order::Initial {
                    before.push(s);
                } else {
                    before.insert(0, s);
                }
            }
            order[t] = Order::Decline;
        }
        // Even leaf edges can change which targets have multiple
        // sources. Recheck both join cuts on the actual stream.
        let original = self.pending.clone();
        let bounds = std::mem::take(&mut self.product_bounds);
        self.split_join_bounds();
        self.split_fixed_product_joins();
        if !self.product_bounds.is_empty() {
            self.product_bounds = bounds;
            self.pending = original;
            return false;
        }
        aligned.defaults.clear();
        *self = aligned;
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn record(g: &mut Graph, x: Id, provide: bool) -> Id {
        let id = g.port();
        g.product(id, [(Field::Name("x".into()), x)].into(), provide);
        id
    }

    fn graph() -> (Graph, Id, Id) {
        let mut g = Graph::default();
        let value = g.literal(Bound::scalar(Base::Int));
        let output = g.port();
        let a = record(&mut g, value, true);
        let b = record(&mut g, output, false);
        g.flow(a, b);
        // A nominal in another part of the component precludes
        // unconditional sharing of the initial equation prefix.
        let item = g.port();
        g.variant(
            Head {
                owner: Nominal::Enum(0),
                name: "choice".into(),
                layout: None,
            },
            item,
            true,
        );
        (g, value, output)
    }

    #[test]
    fn scalar_defaults_follow_initial_edges_but_precede_generated_fields() {
        let (mut g, value, output) = graph();
        let other = g.literal(Bound::scalar(Base::Int));
        let first = g.port();
        g.flow(value, first);
        g.alternative(other, first);
        g.alternative(other, output);
        let mut full = g.clone();
        full.defaults.clear();
        full.flow(other, first);
        full.flow(other, output);
        assert_eq!(full.solve(), Some(true));
        assert_eq!(g.solve(), Some(true));
        assert_eq!(g.ports[first].before.as_slice(), &[value, other]);
        assert_eq!(g.ports[output].before.as_slice(), &[other, value]);
        for (a, b) in g.ports.iter().zip(full.ports.iter()) {
            assert_eq!(a.before, b.before);
            assert_eq!(a.upper, b.upper);
            assert_eq!(a.lower, b.lower);
        }
    }

    #[test]
    fn a_repeated_default_keeps_one_predecessor_per_source() {
        let (mut g, value, output) = graph();
        g.alternative(value, output);
        assert_eq!(g.solve(), Some(true));
        assert_eq!(g.ports[output].before.as_slice(), &[value]);
    }

    #[test]
    fn a_default_must_still_meet_the_projected_field_bound() {
        let (mut g, _, output) = graph();
        let other = g.literal(Bound::scalar(Base::Str));
        g.require(output, Bound::scalar(Base::Int));
        g.alternative(other, output);
        assert_eq!(g.solve(), Some(false));
    }

    #[test]
    fn only_indirect_operator_inputs_reuse_the_cut() {
        for direct in [false, true] {
            let (mut g, _, output) = graph();
            let carrier = g.arithmetic(output, output, Infix::Add, 0).unwrap();
            let to = if direct { carrier } else { output };
            let other = g.literal(Bound::scalar(Base::Int));
            g.alternative(other, to);
            let mut open = g.snapshot();
            let mut cut = None;
            assert_eq!(open.solve_cut(None, &mut cut), Some(true));
            let (initial, aligned) = cut.unwrap();
            g.defaults.clear();
            g.flow(other, to);
            let mut full = g.clone();
            assert_eq!(full.solve(), Some(true));
            let resumed = g.resume_defaults(initial, aligned);
            assert_eq!(resumed, !direct);
            let result = if resumed {
                g.finish_values()
            } else {
                g.solve()
            };
            assert_eq!(result, Some(true));
            assert_eq!(g.ports[to].before, full.ports[to].before);
            assert_eq!(g.ports[carrier].upper, full.ports[carrier].upper);
        }
    }

    #[test]
    fn a_field_equation_can_reveal_a_structured_default_after_closure() {
        let (mut g, _, output) = graph();
        let item = g.port();
        let product = record(&mut g, item, true);
        let source = g.port();
        let from = record(&mut g, product, true);
        let to = record(&mut g, source, false);
        g.flow(from, to);
        g.alternative(source, output);
        let mut cut = None;
        assert_eq!(g.snapshot().solve_cut(None, &mut cut), Some(true));
        assert!(cut.is_none());
        assert_eq!(g.solve(), Some(true));
        assert_eq!(g.product_bounds[&output], [source]);
    }
}
