//! A cut and its continuation can share the aligned products when
//! every new equation connects unstructured classes. A simple cut can
//! check its value bounds without duplicating the entire aligned graph.
use super::*;

mod observers;

pub(super) struct Cut {
    pub(super) initial: usize,
    pub(super) common_model: bool,
    ports: usize,
    leaves: bool,
}

impl Cut {
    // No generated equations. Adding edges between leaves keeps
    // only_scalar_edges true, even with isolated function declarations.
    pub(super) fn observe_scalar(&mut self, g: &Graph) {
        self.leaves =
            g.shared.values.is_empty() && g.defaults.iter().all(|d| g.leaf(d.from) && g.leaf(d.to));
        self.common_model = self.leaves;
    }

    pub(super) fn observe(&mut self, g: &Graph, shapes: &shape::Classes) {
        // resolve_elements may rebuild the skeleton for a compound Fold
        // result. Otherwise it only adds equations. Two final leaves were
        // also leaves before any child equations or element demands.
        self.leaves = self.ports == g.ports.len()
            && g.product_bounds.is_empty()
            && g.defaults
                .iter()
                .all(|d| shapes.unstructured(d.from) && shapes.unstructured(d.to))
            && Self::same_shared_observations(g, shapes);
    }

    // LeafExtension.observation. Equality paths end at the affected
    // leaves. A weak variable may observe their merge even if no
    // constructor changes. Check whole classes, not just port numbers.
    fn same_shared_observations(g: &Graph, shapes: &shape::Classes) -> bool {
        if g.shared.values.is_empty() {
            return true;
        }
        let root = |i| shapes.representative(i);
        let mut observed = g.shared.values.values().map(|&i| root(i));
        if g.defaults.len() == 1 {
            let d = &g.defaults[0];
            let (s, t) = (root(d.from), root(d.to));
            return s == t || !observed.any(|i| i == s || i == t);
        }
        let observed: PortSet = observed.collect();
        g.defaults.iter().all(|d| {
            let (s, t) = (root(d.from), root(d.to));
            s == t || (!observed.contains(&s) && !observed.contains(&t))
        })
    }
}

// When the cut can be checked in place, the open graph itself is
// the checkpoint. Otherwise save the alignment before the value solve.
pub(in super::super) struct Alignment {
    cut: Cut,
    saved: Option<Graph>,
    closed: Option<Closed>,
}

// Keep a completed sweep separate until replay has established that
// every old supplier edge is retained (Upper.Delta.resume_extension).
struct Closed {
    caps: Vec<Option<Bound>>,
    delta: UpperDelta,
    #[cfg(test)]
    history: upper_probe::Inputs,
}

impl Closed {
    fn install(self, g: &mut Graph) -> UpperDelta {
        debug_assert_eq!(self.caps.len(), g.ports.len());
        for (p, upper) in g.ports.iter_mut().zip(self.caps) {
            p.upper = upper;
        }
        #[cfg(test)]
        {
            g.upper_uses = self.history;
        }
        self.delta
    }
}

// DecisionOrigin.defer. A saved graph is already projected. A collector
// supplies the same input stream but its operators are absent in the cut.
pub(in super::super) enum CutOrigin<'a> {
    Saved(&'a Graph),
    Decision(&'a mut Graph),
}

impl CutOrigin<'_> {
    fn base(&self) -> &Graph {
        match self {
            Self::Saved(g) => g,
            Self::Decision(g) => g,
        }
    }

    fn restore(self) -> Graph {
        match self {
            Self::Saved(g) => g.clone(),
            Self::Decision(g) => g.decision_probe(),
        }
    }
}

impl Graph {
    #[cfg(test)]
    fn solve_cut(
        &mut self,
        prefix: Option<&mut ShapeWork>,
        aligned: &mut Option<Alignment>,
    ) -> Option<bool> {
        self.solve_cut_from(prefix, aligned, None)
    }

    pub(in super::super) fn solve_cut_from(
        &mut self,
        mut prefix: Option<&mut ShapeWork>,
        aligned: &mut Option<Alignment>,
        original: Option<CutOrigin<'_>>,
    ) -> Option<bool> {
        // Keep phases that can rewrite the initial stream, observe
        // class identity or require another closure on the ordinary
        // path. Conditional presence still needs the open template.
        if !self.indexed_writes.is_empty()
            || self.may_meet_option_inputs()
            || self.casts.is_some()
            || self.has_top
            || self.families.is_some()
            || !self.spreads.is_empty()
            || !self.product_bounds.is_empty()
            || self.has_dense_operations()
            || self.defaults.iter().any(|d| d.thunk || d.missing.is_some())
        {
            return self.solve_inner(prefix);
        }
        let initial = self.pending.len();
        let mut width = width::Width::new(self);
        let width_idle = self.product_inputs.is_empty()
            && self.tuple_reads.is_empty()
            && self.field_reads.is_empty()
            && self.required.is_empty()
            && self.optional.is_empty();
        let mut cut = Cut {
            initial,
            common_model: false,
            ports: self.ports.len(),
            leaves: false,
        };
        let shared_prefix = matches!(prefix, Some(ShapeWork::Prefix(_)));
        if !self.align_with_cut(&mut width, prefix.as_deref_mut(), Some(&mut cut))?
            || !width.finish(self)
        {
            return Some(false);
        }
        // With product inputs, Width runs even without defaults. With
        // no structural lower bounds it never walks scalar predecessors.
        // Without products, the skipped width pass must also have
        // nothing to consume (in particular no deferred tuple reads).
        let same_width = !self.product_inputs.is_empty()
            || (width_idle
                && self.products.is_empty()
                && self.tuple_reads.is_empty()
                && self.field_reads.is_empty()
                && self.required.is_empty()
                && self.optional.is_empty());
        if cut.leaves && same_width && self.product_bounds.is_empty() {
            if cut.common_model
                && let Some(origin) = original
                && let Some(mut targets) = self.separated(&origin)
            {
                #[cfg(test)]
                let mut reference = self.clone();
                self.replay_defaults(origin.base(), initial, &mut targets);
                if self.finish_values() == Some(true) {
                    #[cfg(test)]
                    assert_eq!(reference.finish_values(), Some(true));
                    return Some(true);
                }
                // Only the successful result implies acceptance of
                // the cut. Restore its diagnostic priority exactly.
                *self = origin.restore();
                // A common model borrows its closed classes immutably.
                return self.solve_cut_from(prefix, aligned, None);
            }
            let mut closed = None;
            if self.check_leaf_cut(&mut closed) {
                *aligned = Some(Alignment {
                    cut,
                    saved: None,
                    closed,
                });
                return Some(true);
            }
            // Do not introduce an extra whole-graph checkpoint where
            // the old solver had a shared prefix or no product edges.
            if !shared_prefix && !self.product_inputs.is_empty() {
                *aligned = Some(Alignment {
                    cut,
                    saved: Some(self.snapshot()),
                    closed: None,
                });
            }
        }
        self.finish_values()
    }

    // A successful value solve on this cut could affect the decision
    // only through the kinds of the alternative sources. They remain
    // leaves, so include_default always adds the original edge. No
    // conditional template or other result of this solve escapes.
    fn check_leaf_cut(&mut self, closed: &mut Option<Closed>) -> bool {
        // No structural selection, lexical scope or row check may be
        // pending. Row routing alone cannot change a port's bounds.
        if !self.shared.values.is_empty()
            || self.has_top
            || !self.elements.is_empty()
            || self.role_slots.is_some()
            || self
                .operators
                .iter()
                .any(|&(i, _, op)| op == Arithmetic::Eq && !self.leaf(i))
            || !self.rigid.is_empty()
            || !self.local_rows.is_empty()
            || !self.pure_rows.is_empty()
            || !self.displays.is_empty()
            || self.defaults.is_empty()
            || !self
                .defaults
                .iter()
                .all(|d| !d.thunk && d.missing.is_none() && self.leaf(d.from) && self.leaf(d.to))
        {
            return false;
        }
        if !self.operators.is_empty() || !self.comparisons.is_empty() {
            return self.check_operator_cut();
        }
        // The open graph must expose its original caps to include_default.
        // Reuse the same buffer to save the propagated caps. Raw masks
        // may change representation on another meet, so restart them.
        let mut caps: Vec<_> = self.ports.iter().map(|p| p.upper).collect();
        #[cfg(test)]
        let mut history = self.upper_uses.clone();
        let mut delta = self.path_bounds::<true>();
        let ok = self
            .opposed_ports()
            .all(|(_, p)| !p.top() && p.accepts_lower())
            && self.numeric_elements();
        for (port, cap) in self.ports.iter_mut().zip(&mut caps) {
            std::mem::swap(&mut port.upper, cap);
        }
        #[cfg(test)]
        std::mem::swap(&mut self.upper_uses, &mut history);
        if ok
            && self.quantified.is_empty()
            && let Some(work) = &mut delta.0
        {
            for d in &self.defaults {
                // A new edge may be the first predecessor of d.to. Test
                // its closed cap, never the old adjacency or original cap.
                if d.from != d.to && caps[d.to].is_some() && work.last() != Some(&d.to) {
                    work.push(d.to);
                }
            }
            *closed = Some(Closed {
                caps,
                delta,
                #[cfg(test)]
                history,
            });
        }
        ok
    }

    // ValueCheckpoint.resume. With no structural equality, selection
    // only tightens caps, resolves comparisons, appends carrier links,
    // and can raise a division result's floor. Never call check_bounds
    // on this path: publishing annotations can erase predecessors.
    fn check_operator_cut(&mut self) -> bool {
        let saved: Vec<_> = self
            .ports
            .iter()
            .enumerate()
            .map(|(i, p)| (p.upper, p.lower, p.dividing(), self.before[i].len()))
            .collect();
        let operators = self.operators.clone();
        let comparisons = self.comparisons.clone();
        let sites = self.operator_sites.clone();
        let error = self.order_error.clone();
        let projections = self.projections.len();
        #[cfg(test)]
        let history = self.upper_uses.clone();

        if let Some(root) = self.initializer
            && self.is_arrow(root)
        {
            self.projections.push(root);
        }
        let mut upper = UpperDelta::default();
        let ok = self.resolve_operators(&mut upper) == Some(true) && {
            if !self.quantified.is_empty() {
                upper = UpperDelta::default();
            }
            upper.finish(self);
            self.opposed_ports()
                .all(|(_, p)| !p.top() && p.accepts_lower())
                && self.numeric_elements()
        };

        debug_assert_eq!(self.ports.len(), saved.len());
        for (i, (p, (cap, lower, dividing, n))) in self.ports.iter_mut().zip(saved).enumerate() {
            p.upper = cap;
            p.lower = lower;
            p.set_dividing(dividing);
            debug_assert!(self.before[i].len() >= n);
            self.before.truncate(i, n);
        }
        self.operators = operators;
        self.comparisons = comparisons;
        self.operator_sites = sites;
        self.projections.truncate(projections);
        self.order_error = error;
        #[cfg(test)]
        {
            self.upper_uses = history;
        }
        ok
    }

    pub(in super::super) fn solve_continuation(
        &mut self,
        open: Self,
        prefix: Option<&mut ShapeWork>,
        aligned: Option<Alignment>,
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
        let mut closed = None;
        let resumed = if open.defaults.iter().any(|d| d.missing.is_some()) {
            self.template = Some(Box::new(open));
            false
        } else if let Some(alignment) = aligned {
            closed = alignment.closed;
            self.resume_defaults(alignment.cut, alignment.saved.unwrap_or(open))
        } else {
            false
        };
        let result = if resumed {
            let upper = closed.map(|c| c.install(self)).unwrap_or_default();
            self.finish_values_from(upper)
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
    fn solve_linked_bounds(&mut self, mut prefix: Option<&mut ShapeWork>) -> Option<bool> {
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

    fn resume_defaults(&mut self, cut: Cut, mut aligned: Self) -> bool {
        let initial = cut.initial;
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
        let mut affected = vec![false; self.ports.len()];
        for &(_, t) in self.pending.range(initial..) {
            if !self.before[t].is_empty() {
                return false;
            }
            affected[t] = true;
        }
        // LeafExtension.same_head. With a single certified model the
        // added targets are leaves. They supply no new nominal, list
        // or product joins. Separate cuts still need the stream check.
        if self.operators.iter().any(|&(i, ..)| affected[i])
            || (!cut.common_model && !self.same_join_stream())
        {
            return false;
        }

        aligned.replay_defaults(self, initial, &mut affected);
        *self = aligned;
        true
    }

    // ShapeQueue.batchReplay. For each affected leaf, the old
    // alignment has D(initial ++ children). Replay initial ++ added
    // once, then the saved row, keeping the first copy of each edge.
    // Keep scratch private. Even truncation can leave a promoted row
    // and a larger backing table in a long-lived collector.
    fn replay_defaults(&mut self, base: &Graph, initial: usize, affected: &mut [bool]) {
        let mut scratch = inputs::Inputs::default();
        let mut seen = Incoming::new(self.ports.len());
        let added = self
            .defaults
            .iter()
            .filter(|d| d.from != d.to)
            .map(|d| (d.from, d.to));
        for (s, t) in base.pending.range(..initial).copied().chain(added.clone()) {
            if affected[t] && seen.insert(s, t) {
                scratch.push(t, s);
            }
        }
        for (_, t) in added {
            if std::mem::take(&mut affected[t]) {
                for &s in &self.before[t] {
                    if seen.insert(s, t) {
                        scratch.push(t, s);
                    }
                }
                self.before.truncate(t, 0);
                for &s in &scratch[t] {
                    self.before.push(t, s);
                }
            }
        }
        self.defaults.clear();
    }

    // A leaf edge can create a new join. Recheck both cuts on the
    // actual stream, including possible fresh sequence centers.
    fn same_join_stream(&mut self) -> bool {
        if self.pending.len() < 2
            || (!self.has_nominal_heads()
                && !self.mixed_branch_heads()
                && !self.has_fixed_product_join_heads())
        {
            return true;
        }
        let ports = self.ports.len();
        let original = self.pending.clone();
        let bounds = std::mem::take(&mut self.product_bounds);
        #[cfg(test)]
        let history = self.upper_uses.clone();
        self.split_join_bounds();
        self.split_fixed_product_joins();
        if self.product_bounds.is_empty() && self.ports.len() == ports {
            return true;
        }
        self.product_bounds = bounds;
        self.pending = original;
        debug_assert!(self.arrows.iter().all(|&(i, _)| i < ports));
        debug_assert!(
            self.products
                .keys()
                .chain(self.variants.keys())
                .all(|&i| i < ports)
        );
        debug_assert!(
            self.list_heads
                .values()
                .all(|&id| id < ports && self.list_center(id).is_some_and(|i| i < ports))
        );
        debug_assert!(self.covariant_joins.values().all(|&id| id < ports));
        self.ports.truncate(ports);
        #[cfg(test)]
        {
            self.upper_uses = history;
        }
        false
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
    fn a_projected_cut_matches_a_saved_cut_and_leaves_the_collector_intact() {
        for cap in [Base::Int, Base::Str] {
            for source in [Base::Int, Base::Str] {
                for shared in [false, true] {
                    let (mut parent, value, output) = graph();
                    let alt = parent.literal(Bound::scalar(source));
                    parent.require(output, Bound::scalar(cap));
                    parent.alternative(alt, output);
                    parent.operators.push((output, value, Arithmetic::Eq));
                    if shared {
                        parent.shared.values.insert((0, output), output);
                    }
                    let saved = parent.clone();
                    let mut reference = parent.decision_probe();
                    let mut probe = parent.decision_probe();
                    let expected = reference.solve();
                    assert_eq!(expected, Some(cap == Base::Int && source == Base::Int));
                    assert_eq!(probe.solve_from(Some(&mut parent)), expected);
                    assert_values(&probe, &reference);
                    assert_eq!(probe.pending, reference.pending);
                    assert_eq!(probe.defaults.len(), reference.defaults.len());
                    assert_eq!(
                        probe.failed_bound.is_some(),
                        reference.failed_bound.is_some()
                    );
                    assert_eq!(
                        probe.product_error.is_some(),
                        reference.product_error.is_some()
                    );
                    assert_values(&parent, &saved);
                    assert_eq!(parent.pending, saved.pending);
                    assert_eq!(parent.defaults.len(), saved.defaults.len());
                }
            }
        }
    }

    #[test]
    fn a_shared_slot_observes_an_entire_class_even_through_a_generated_field() {
        for at_output in [false, true] {
            for count in [1, 3] {
                let (mut g, value, output) = graph();
                let other = g.port();
                let watched = g.port();
                g.flow(watched, if at_output { value } else { other });
                g.shared.values.insert((0, watched), watched);
                for _ in 0..count {
                    let source = g.literal(Bound::scalar(Base::Int));
                    g.alternative(source, output);
                }
                let mut reference = g.clone();
                let mut first = reference.snapshot();
                assert_eq!(first.solve_inner(None), Some(true));
                let expected = reference.solve_continuation(first, None, None);
                let mut open = g.snapshot();
                let mut aligned = None;
                assert_eq!(open.solve_cut(None, &mut aligned), Some(true));
                assert_eq!(aligned.is_some(), !at_output);
                if let Some(alignment) = &aligned {
                    assert!(alignment.cut.common_model);
                }
                assert_eq!(g.solve_continuation(open, None, aligned), expected);
                assert_values(&g, &reference);
                assert_eq!(g.shared.demanded, reference.shared.demanded);
                assert_eq!(g.shared.heads, reference.shared.heads);
            }
        }
    }

    #[test]
    fn the_option_pass_needs_two_consecutive_declared_layers() {
        for depth in 0..=4 {
            for producer in [false, true] {
                let (mut g, value, output) = graph();
                g.option_owner = Some(0);
                let head = Head {
                    owner: Nominal::Enum(0),
                    name: "opt".into(),
                    layout: None,
                };
                let mut item = value;
                for i in 0..depth {
                    item = g.variant(head.clone(), item, producer && i + 1 == depth);
                }
                for _ in 0..3 {
                    g.variant(head.clone(), value, true);
                }
                g.ports[item].item_origin = ItemOrigin::Declaration;
                g.list(item, false);
                g.list(output, true);
                assert_eq!(g.may_meet_option_inputs(), depth >= 2 && !producer);
            }
        }
    }

    #[test]
    fn compare_four_leaf_default_subsets_with_a_full_second_alignment() {
        let pairs = [
            (0, 1),
            (1, 0),
            (2, 3),
            (3, 0),
            (1, 2),
            (0, 2),
            (3, 1),
            (2, 0),
        ];
        for mask in 1..256 {
            let (mut g, value, output) = graph();
            let ids = [value, output, g.port(), g.port()];
            for (bit, &(x, y)) in pairs.iter().enumerate() {
                if mask & (1 << bit) != 0 {
                    g.alternative(ids[x], ids[y]);
                } else {
                    g.flow(ids[x], ids[y]);
                }
            }
            let mut full = g.clone();
            let mut first = full.snapshot();
            assert_eq!(first.solve_inner(None), Some(true));
            assert_eq!(full.solve_continuation(first, None, None), Some(true));
            let mut fused = g.clone();
            assert_eq!(fused.solve(), Some(true));
            assert_values(&fused, &full);
            let mut open = g.snapshot();
            let mut aligned = None;
            assert_eq!(open.solve_cut(None, &mut aligned), Some(true));
            assert!(aligned.as_ref().unwrap().cut.common_model, "mask {mask}");
            assert_eq!(g.solve_continuation(open, None, aligned), Some(true));
            assert_values(&g, &full);
        }
    }

    #[test]
    fn a_demand_must_reach_the_new_row_before_it_can_observe_a_division() {
        for demanded in [false, true] {
            let (mut g, value, target) = graph();
            let out = g.arithmetic(value, value, Infix::Div, 1).unwrap();
            let alias = g.port();
            g.flow(target, alias);
            if demanded {
                g.require(alias, Bound::scalar(Base::Float));
            }
            g.alternative(out, target);
            let mut open = g.snapshot();
            let mut plan = None;
            assert_eq!(
                open.solve_cut_from(None, &mut plan, Some(CutOrigin::Saved(&g))),
                Some(true)
            );
            assert_eq!(open.defaults.is_empty(), !demanded);
        }
    }

    #[test]
    fn one_value_pass_preserves_both_directions_of_operator_and_range_dependencies() {
        // Lower evidence can reach a reader; a cap can travel back
        // from a target. A shared input alone does not imply either.
        let mut count = 0;
        for bits in 0..512 {
            let (mut g, value, target) = graph();
            let left = g.port();
            let right = g.port();
            let range = g.literal(Bound::RANGE);
            let arg = g.port();
            let item = g.port();
            g.elements.push((arg, None, item));
            g.flow(range, arg);
            g.flow(value, left);
            g.flow(item, right);
            let out = g.arithmetic(left, right, Infix::Div, 2).unwrap();
            g.reopen_order(left, right, None, None);
            for (k, (a, b)) in [
                (target, left),
                (right, left),
                (left, right),
                (target, arg),
                (out, value),
                (left, target),
                (out, right),
            ]
            .into_iter()
            .enumerate()
            {
                if bits & (1 << k) != 0 {
                    g.flow(a, b);
                }
            }
            if bits & 128 != 0 {
                g.require(target, Bound::scalar(Base::Int));
            }
            g.alternative(if bits & 256 != 0 { out } else { value }, target);
            let mut reference = g.clone();
            let mut cut = reference.snapshot();
            let expected = cut.solve_inner(None).and_then(|ok| {
                if ok {
                    reference.solve_continuation(cut, None, None)
                } else {
                    Some(false)
                }
            });
            let mut trial = g.snapshot();
            let mut plan = None;
            let actual = trial
                .solve_cut_from(None, &mut plan, Some(CutOrigin::Saved(&g)))
                .and_then(|ok| {
                    if !ok {
                        return Some(false);
                    }
                    if trial.defaults.is_empty() {
                        count += 1;
                        g = trial;
                        Some(true)
                    } else {
                        g.solve_continuation(trial, None, plan)
                    }
                });
            assert_eq!(actual, expected, "graph {bits}");
            if actual == Some(true) {
                assert_values(&g, &reference);
                assert_eq!(g.elements.len(), reference.elements.len());
            }
        }
        assert!(count > 0 && count < 512, "fused {count}");
    }

    #[test]
    fn product_free_defaults_match_two_fresh_solves() {
        // Vary the structural pass, row visibility, display check,
        // range read and whether a value depends on the new edge.
        let mut combined = [0; 2];
        for bits in 0..256 {
            let mut g = Graph::default();
            let arg = g.literal(if bits & 2 == 0 {
                Bound::RANGE
            } else {
                Bound::scalar(Base::Int)
            });
            let source = g.literal(if bits & 4 == 0 {
                Bound::RANGE
            } else {
                Bound::scalar(Base::Str)
            });
            let target = g.port();
            let item = g.port();
            let row = g.row();
            if bits & 1 != 0 {
                g.variant(
                    Head {
                        owner: Nominal::Enum(0),
                        name: "choice".into(),
                        layout: None,
                    },
                    item,
                    true,
                );
            }
            if bits & 8 != 0 {
                g.elements
                    .push((if bits & 16 == 0 { arg } else { target }, None, item));
            }
            if bits & 32 != 0 {
                g.emit(
                    Operation {
                        parent: 1,
                        op: 1,
                        name: "op".into(),
                    },
                    row,
                );
            }
            g.pure_rows.push(row);
            let display = if bits & 64 == 0 {
                target
            } else {
                g.arrow(arg, item, row)
            };
            g.displays.push((display, Formatting::Debug));
            if bits & 128 != 0 {
                g.flow(arg, target);
            }
            g.alternative(source, target);
            let mut reference = g.clone();
            let mut cut = g.snapshot();
            let expected = cut.solve_inner(None).and_then(|ok| {
                if ok {
                    reference.solve_continuation(cut, None, None)
                } else {
                    Some(false)
                }
            });
            let mut trial = g.snapshot();
            let mut plan = None;
            let actual = trial
                .solve_cut_from(None, &mut plan, Some(CutOrigin::Saved(&g)))
                .and_then(|ok| {
                    if !ok {
                        return Some(false);
                    }
                    if trial.defaults.is_empty() {
                        combined[bits & 1] += 1;
                        g = trial;
                        Some(true)
                    } else {
                        g.solve_continuation(trial, None, plan)
                    }
                });
            assert_eq!(actual, expected, "graph {bits}");
            if actual == Some(true) {
                assert_values(&g, &reference);
                assert_eq!(g.visible(row), reference.visible(row));
                assert_eq!(g.elements.len(), reference.elements.len());
            }
        }
        assert!(combined.into_iter().all(|n| n > 0), "{combined:?}");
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
        assert_eq!(&g.before[first], &[value, other]);
        assert_eq!(&g.before[output], &[other, value]);
        for (i, (a, b)) in g.ports.iter().zip(full.ports.iter()).enumerate() {
            assert_eq!(g.before[i], full.before[i]);
            assert_eq!(a.upper, b.upper);
            assert_eq!(a.lower, b.lower);
        }
    }

    #[test]
    fn a_repeated_default_keeps_one_predecessor_per_source() {
        let (mut g, value, output) = graph();
        g.alternative(value, output);
        assert_eq!(g.solve(), Some(true));
        assert_eq!(&g.before[output], &[value]);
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
    fn a_leaf_cut_restores_caps_before_the_continuation() {
        for alternative in [Base::Int, Base::Str] {
            let (mut g, value, output) = graph();
            g.require(output, Bound::scalar(Base::Int));
            let other = g.literal(Bound::scalar(alternative));
            g.alternative(other, output);
            let mut reference = g.clone();
            let mut open = g.snapshot();
            let mut cut = None;
            assert_eq!(open.solve_cut(None, &mut cut), Some(true));
            assert!(cut.as_ref().is_some_and(|c| c.saved.is_none()));
            assert_eq!(open.ports[value].upper, None);

            // Solve both phases independently from the original graph.
            let mut full = reference.snapshot();
            assert_eq!(full.solve_inner(None), Some(true));
            assert_eq!(full.ports[value].upper, Some(Bound::scalar(Base::Int)));
            let expected = reference.solve_continuation(full, None, None);
            assert_eq!(expected, Some(alternative == Base::Int));
            assert_eq!(g.solve_continuation(open, None, cut), expected);
            assert_eq!(g.ports.len(), reference.ports.len());
            for (i, (actual, wanted)) in g.ports.iter().zip(reference.ports.iter()).enumerate() {
                assert_eq!(g.before[i], reference.before[i]);
                assert_eq!(actual.upper, wanted.upper);
                assert_eq!(actual.lower, wanted.lower);
            }
        }
    }

    #[test]
    fn an_incompatible_field_preserves_the_failure_of_the_cut() {
        let (mut g, value, output) = graph();
        g.require(output, Bound::scalar(Base::Str));
        let other = g.literal(Bound::scalar(Base::Str));
        g.alternative(other, output);
        let mut cut = None;
        assert_eq!(g.solve_cut(None, &mut cut), Some(false));
        let saved = cut.unwrap().saved.unwrap();
        assert_eq!(saved.ports[value].upper, None);
        assert_eq!(g.ports[value].upper, Some(Bound::scalar(Base::Str)));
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
            let alignment = cut.unwrap();
            g.defaults.clear();
            g.flow(other, to);
            let mut full = g.clone();
            assert_eq!(full.solve(), Some(true));
            let resumed = g.resume_defaults(alignment.cut, alignment.saved.unwrap_or(open));
            assert_eq!(resumed, !direct);
            let result = if resumed {
                g.finish_values()
            } else {
                g.solve()
            };
            assert_eq!(result, Some(true));
            assert_eq!(g.before[to], full.before[to]);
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
    fn assert_values(actual: &Graph, reference: &Graph) {
        assert_eq!(actual.ports.len(), reference.ports.len());
        for (i, (p, q)) in actual.ports.iter().zip(reference.ports.iter()).enumerate() {
            assert_eq!(actual.before[i], reference.before[i]);
            assert_eq!(p.lower, q.lower);
            assert_eq!(p.upper, q.upper);
            assert_eq!(p.dividing(), q.dividing());
        }
        assert_eq!(actual.operators, reference.operators);
        assert_eq!(actual.comparisons.len(), reference.comparisons.len());
        assert_eq!(actual.projections, reference.projections);
        assert_eq!(actual.rows.len(), reference.rows.len());
        for (a, b) in actual.rows.iter().zip(reference.rows.iter()) {
            assert_eq!(a, b);
        }
    }

    #[test]
    fn batches_preserve_the_initial_boundary_and_duplicate_order_at_each_target() {
        let (mut g, child, out) = graph();
        let second = g.port();
        let sources: Vec<_> = (0..64)
            .map(|_| g.literal(Bound::scalar(Base::Int)))
            .collect();
        for i in [1, 0, 1, 2] {
            g.flow(sources[i], out);
        }
        for i in (0..64).rev() {
            g.alternative(sources[i], out);
            g.alternative(sources[i / 2], second);
            g.alternative(sources[i], out);
        }
        g.alternative(child, second);
        g.alternative(out, out);
        let mut reference = g.clone();
        let mut open = g.snapshot();
        let mut cut = None;
        assert_eq!(open.solve_cut(None, &mut cut), Some(true));
        let alignment = cut.unwrap();
        assert_eq!(
            &open.before[out],
            &[sources[1], sources[0], sources[2], child]
        );
        for d in std::mem::take(&mut g.defaults) {
            g.flow(d.from, d.to);
        }
        assert!(g.resume_defaults(alignment.cut, alignment.saved.unwrap_or(open)));
        assert_eq!(g.finish_values(), Some(true));
        let mut full = reference.snapshot();
        assert_eq!(full.solve_inner(None), Some(true));
        assert_eq!(reference.solve_continuation(full, None, None), Some(true));
        assert_values(&g, &reference);
        assert_eq!(g.before[out].last(), Some(&child));
        assert_eq!(g.before[out].len(), 65);
        assert_eq!(g.before[second].len(), 33);
    }

    #[test]
    fn a_division_and_a_comparison_must_not_publish_their_tentative_caps_or_floor() {
        for add in [Base::Int, Base::Str] {
            let (mut g, value, output) = graph();
            let arg = g.literal(Bound::scalar(add));
            let out = g.arithmetic(output, value, Infix::Div, 2).unwrap();
            g.reopen_order(output, value, None, None);
            g.alternative(arg, output);
            let mut reference = g.clone();
            let mut full = reference.snapshot();
            assert_eq!(full.solve_inner(None), Some(true));
            let expected = reference.solve_continuation(full, None, None);
            assert_eq!(expected, Some(add == Base::Int));

            let mut open = g.snapshot();
            let mut cut = None;
            assert_eq!(open.solve_cut(None, &mut cut), Some(true));
            assert!(cut.as_ref().is_some_and(|c| c.saved.is_none()));
            assert!(open.before[out].is_empty());
            assert!(open.ports[out].dividing());
            assert_eq!(open.ports[out].lower, Bound::NEVER);
            assert_eq!(open.ports[output].upper, None);
            assert_eq!(open.comparisons.len(), 1);
            assert_eq!(open.operators, g.operators);
            assert_eq!(g.solve_continuation(open, None, cut), expected);
            assert_values(&g, &reference);
        }
    }

    #[test]
    fn an_unsuccessful_operator_trial_restores_the_graph_before_diagnosing() {
        let (mut g, value, output) = graph();
        let other = g.literal(Bound::scalar(Base::Bool));
        g.arithmetic(value, value, Infix::Div, 1).unwrap();
        g.reopen_order(value, other, None, None);
        g.alternative(value, output);
        let mut open = g.snapshot();
        let mut cut = None;
        let mut reference = g.clone();
        let expected = reference.solve_inner(None);
        assert_eq!(expected, Some(false));
        assert_eq!(open.solve_cut(None, &mut cut), expected);
        let saved = cut.unwrap().saved.unwrap();
        assert_eq!(saved.comparisons.len(), 1);
        assert_eq!(saved.operators, g.operators);
        assert_values(&open, &reference);
    }

    #[test]
    fn a_list_with_no_products_can_resume_from_a_prefix() {
        let mut g = Graph::default();
        let value = g.literal(Bound::scalar(Base::Int));
        let child = g.port();
        let a = g.list(value, true);
        let b = g.list(child, false);
        g.flow(a, b);
        let another = g.literal(Bound::scalar(Base::Int));
        g.alternative(another, child);
        let mut full = g.clone();
        let mut open = g.snapshot();
        let mut prefix = g.default_prefix().unwrap();
        let mut cut = None;
        assert_eq!(open.solve_cut(Some(&mut prefix), &mut cut), Some(true));
        assert!(cut.as_ref().is_some_and(|c| c.saved.is_none()));
        assert_eq!(g.solve_continuation(open, None, cut), Some(true));
        full.defaults.clear();
        full.flow(another, child);
        assert_eq!(full.solve(), Some(true));
        assert_values(&g, &full);
    }

    #[test]
    fn a_disjoint_input_cut_must_not_reintroduce_a_deleted_edge() {
        let (mut g, value, _) = graph();
        let (x, t, a, b) = (g.port(), g.port(), g.port(), g.port());
        let r = record(&mut g, a, false);
        let l = g.list(b, false);
        // Directed narrowing runs only when the graph also includes
        // a fixed element declaration and a second sequence.
        let declared = g.port();
        g.ports[declared].item_origin = ItemOrigin::Declaration;
        g.list(declared, false);
        g.require(x, Bound::scalar(Base::Int));
        g.flow(x, r);
        g.flow(x, l);
        g.flow(x, t);
        let other = g.literal(Bound::scalar(Base::Int));
        g.alternative(value, t);
        g.alternative(other, t);
        let mut open = g.snapshot();
        let mut cut = None;
        assert_eq!(open.solve_cut(None, &mut cut), Some(true));
        assert!(cut.is_none());
        assert_eq!(g.solve_continuation(open, None, cut), Some(true));
        assert_eq!(&g.before[t], &[value, other]);
    }

    #[test]
    fn the_first_incoming_edge_needs_the_cap_computed_by_the_cut() {
        let (mut g, _, _) = graph();
        let (arg, demanded, early, late) = (g.port(), g.port(), g.port(), g.port());
        let cap = Bound::scalar(Base::Int);
        g.flow(arg, demanded);
        g.require(demanded, cap);
        g.flow(early, late);
        g.flow(late, early);
        g.alternative(late, arg);
        g.alternative(late, arg);
        for _ in 0..2048 {
            let (a, b) = (g.port(), g.port());
            g.flow(a, b);
            g.require(b, cap);
        }
        let mut reference = g.clone();
        let mut open = g.snapshot();
        let mut cut = None;
        assert_eq!(open.solve_cut(None, &mut cut), Some(true));
        let closed = cut.as_ref().unwrap().closed.as_ref().unwrap();
        assert_eq!(open.ports[arg].upper, None);
        assert_eq!(closed.caps[arg], Some(cap));
        assert_eq!(closed.delta.0.as_deref(), Some([arg].as_slice()));
        assert_eq!(g.solve_continuation(open, None, cut), Some(true));
        assert_eq!(g.ports[early].upper, Some(cap));
        reference.defaults.clear();
        reference.flow(late, arg);
        assert_eq!(reference.solve(), Some(true));
        assert_values(&g, &reference);
    }

    #[test]
    fn a_raw_cap_cannot_seed_the_sparse_continuation() {
        let (mut g, _, out) = graph();
        let fresh = g.port();
        let raw = Bound {
            scalars: Union::atom(Base::Int).join(Union::atom(Base::Rat)),
            ..Bound::NEVER
        };
        g.require(out, raw);
        g.alternative(fresh, out);
        let mut reference = g.clone();
        let mut open = g.snapshot();
        let mut cut = None;
        assert_eq!(open.solve_cut(None, &mut cut), Some(true));
        assert!(
            cut.as_ref()
                .is_some_and(|a| a.saved.is_none() && a.closed.is_none())
        );
        assert_eq!(g.solve_continuation(open, None, cut), Some(true));
        reference.defaults.clear();
        reference.flow(fresh, out);
        assert_eq!(reference.solve(), Some(true));
        assert_values(&g, &reference);
    }
}
