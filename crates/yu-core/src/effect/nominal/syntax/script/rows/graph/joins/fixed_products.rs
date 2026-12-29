//! §4.7b. Unlike a record width, a positional arity is part of the
//! product head. Keep incompatible fixed products at covariant arm
//! joins as separate lower bounds, not structural equations.
use super::*;

#[cfg(test)]
mod witnesses;

fn incompatible(a: &Product<Id>, b: &Product<Id>) -> bool {
    let (a_tuple, b_tuple) = (product::tuple(a), product::tuple(b));
    a_tuple != b_tuple || a_tuple && a.len() != b.len()
}

// Deduplicate by the entire fixed-product skeleton, not just the
// outer keys. An unknown child must not hide a later arity conflict.
// Memoize pairs: shared product subtrees must not be visited repeatedly.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Relation {
    Same,
    Compatible,
    Disagree,
}

type Relations = rustc_hash::FxHashMap<(Id, Id, usize), Relation>;

fn relation(
    shapes: &shape::JoinProbe<'_>,
    supplied: &[bool],
    x: Id,
    y: Id,
    depth: usize,
    memo: &mut Relations,
    budget: &mut usize,
) -> Option<Relation> {
    *budget = budget.checked_sub(1)?;
    let (x, y) = (shapes.representative(x), shapes.representative(y));
    if x == y {
        return Some(Relation::Same);
    }
    let Some(depth) = depth.checked_sub(1) else {
        return Some(Relation::Compatible);
    };
    let key = (x.min(y), x.max(y), depth);
    if let Some(&known) = memo.get(&key) {
        return Some(known);
    }
    // ProductWitness.probe_iff. A disagreement needs just one
    // path of supplied heads. A sibling known only from a demand
    // neither blocks that path nor provides evidence on another.
    let head = |i: Id| shapes.product(i).filter(|_| supplied[i]);
    let found = match (head(x), head(y)) {
        (None, None) => Relation::Same,
        (Some(a), Some(b)) if incompatible(a, b) => Relation::Disagree,
        (Some(a), Some(b)) if a.keys().eq(b.keys()) => {
            let mut found = Relation::Same;
            for (&u, &v) in a.values().zip(b.values()) {
                match relation(shapes, supplied, u, v, depth, memo, budget)? {
                    Relation::Disagree => {
                        found = Relation::Disagree;
                        break;
                    }
                    Relation::Compatible => found = Relation::Compatible,
                    Relation::Same => (),
                }
            }
            found
        }
        // Width differences of two records are not arity conflicts.
        _ => Relation::Compatible,
    };
    memo.insert(key, found);
    Some(found)
}

impl Graph {
    pub(in super::super) fn has_fixed_product_join_heads(&self) -> bool {
        if self.covariant_joins.is_empty() {
            return false;
        }
        // No second shape pass for uniformly shaped products.
        let mut arity = None;
        let mut record = false;
        for fields in self.products.values() {
            if product::tuple(fields) {
                if record || arity.is_some_and(|old| old != fields.len()) {
                    return true;
                }
                arity = Some(fields.len());
            } else {
                if arity.is_some() {
                    return true;
                }
                record = true;
            }
        }
        false
    }

    pub(in super::super) fn split_fixed_product_joins(&mut self) {
        if self.pending.len() < 2 || !self.has_fixed_product_join_heads() {
            return;
        }
        let Some((first, mut joins)) = self.join_targets(|t| self.covariant_joins.contains(&t))
        else {
            return;
        };

        // Only covariant branch results can split here. Preserve
        // ordinary collection centers and pattern binders.
        self.list_join_centers(&mut joins, false);
        let Some(mut shapes) = shape::JoinProbe::for_joins(
            self.ports.iter().map(|p| p.arrow),
            &self.products,
            &self.lists,
            &self.variants,
            &self.pending,
            &joins,
            &self.spreads,
        ) else {
            return;
        };
        if self
            .restore_join_demands(&mut shapes, &mut joins, false)
            .is_none()
        {
            return;
        }
        let root = |i| shapes.representative(i);
        let cuts = self
            .pending
            .iter()
            .filter_map(|&(s, t)| (joins[t] && root(s) != root(t)).then(|| (root(s), root(t))));
        // A mismatch needs two distinct supplied product sources.
        // Non-product sources never enter the propagation worklist.
        let mut sources = cuts
            .clone()
            .map(|(s, _)| s)
            .filter(|&s| shapes.product(s).is_some());
        let Some(first_product) = sources.next() else {
            return;
        };
        if !sources.any(|s| s != first_product) {
            return;
        }
        let mut edges = JoinGraph::new(first, cuts);
        let mut mixed = vec![false; self.ports.len()];
        let mut supplied = vec![false; self.ports.len()];
        let mut invalid = vec![false; self.ports.len()];
        for &i in &self.provided {
            let r = root(i);
            // Shape closure may enlarge the temporary record skeleton
            // via another producer or a demand. That is not evidence
            // that every producer supplies the additional fields.
            if self.closed_product(i)
                && self
                    .products
                    .get(&i)
                    .zip(shapes.product(r))
                    .is_some_and(|(actual, closed)| actual.keys().eq(closed.keys()))
            {
                supplied[r] = true;
            } else {
                invalid[r] = true;
            }
        }
        for (known, invalid) in supplied.iter_mut().zip(invalid) {
            *known &= !invalid;
        }
        // The extra join probe is optional and bounded. In a large
        // graph of unrelated record widths, decline this pass before
        // removing any edges rather than doing quadratic work.
        let mut budget = TREE_LIMIT.saturating_add(self.ports.len().saturating_mul(4));
        let mut blocked = Vec::new();
        let mut work = Vec::new();
        for (s, row) in edges.active() {
            let targets = &row.outgoing;
            if targets.is_empty() || shapes.product(s).is_none() {
                continue;
            }
            // Every source entering the worklist needs a closed
            // head. Width inferred from an open demand is insufficient.
            if supplied[s] {
                work.extend(targets.iter().map(|&t| (s, t)));
            } else {
                blocked.extend_from_slice(targets);
            }
        }
        let mut memo = Relations::default();
        let mut seen = rustc_hash::FxHashSet::default();
        while let Some((s, t)) = work.pop() {
            let Some(left) = budget.checked_sub(1) else {
                return;
            };
            budget = left;
            if mixed[t] || s == t || !seen.insert((s, t)) {
                continue;
            }
            let mut same = false;
            for &k in &edges[t].kinds {
                let Some(found) = relation(
                    &shapes,
                    &supplied,
                    k,
                    s,
                    FIELD_DEPTH,
                    &mut memo,
                    &mut budget,
                ) else {
                    return;
                };
                #[cfg(test)]
                witnesses::capture(&shapes, &supplied, k, s, found);
                match found {
                    Relation::Disagree => {
                        mixed[t] = true;
                        break;
                    }
                    Relation::Same => same = true,
                    Relation::Compatible => (),
                }
            }
            if !mixed[t] && !same {
                edges.add_kind(t, s);
                // Bound pending propagation as well as comparisons.
                if edges[t].outgoing.len() > budget.saturating_sub(work.len()) {
                    return;
                }
                work.extend(edges[t].outgoing.iter().map(|&next| (s, next)));
            }
        }
        let seeds: Vec<_> = mixed
            .iter()
            .enumerate()
            .filter_map(|(i, &mixed)| mixed.then_some(i))
            .collect();
        // Depth and budget bound comparisons even on cyclic equations.
        // Validate the skeleton before applying a proposed split.
        if seeds.is_empty() || shapes.acyclic().is_none() {
            return;
        }
        let mut separate = vec![false; self.ports.len()];
        for i in edges.closure(seeds, |row| &row.outgoing) {
            separate[i] = true;
        }
        // A compatible upstream record width join must remain an
        // ordinary shape join. Even if its temporary head is known from
        // another demand, its final field promises may differ. Do not
        // separate its consumer provisionally.
        for &(s, t) in &self.pending {
            let s = root(s);
            let t_root = root(t);
            if joins[t]
                && separate[t_root]
                && !separate[s]
                && !edges[s].incoming.is_empty()
                && (shapes.product(s).is_some() || !edges[s].kinds.is_empty())
            {
                blocked.push(t_root);
            }
        }

        // The whole type in an invariant position remains one shape.
        // In particular the reference payload is an arrow sharing a
        // center in its input and output. Do not split that center, its
        // descendants, or a branch that supplies an invariant position.
        let mut invariant = vec![false; self.ports.len()];
        // A new literal can still choose a common lower bound for
        // the result of a case. Its stored inputs and any declared
        // view of the same center keep their own invariant roots.
        let mut invariant_work: Vec<_> = self
            .lists
            .values()
            .filter(|&&i| {
                !self.constructor_center(i) || self.ports[i].item_origin == ItemOrigin::Declaration
            })
            .map(|&i| root(i))
            .collect();
        // The built-in option's payload is covariant even in a
        // probe without general layout metadata. An enclosing fixed
        // sequence or reference still visits it in the walk below.
        invariant_work.extend(self.variants.values().filter_map(|(head, item)| {
            (head.owner == Nominal::Reference || !self.option_head(head) && !casts::covariant(head))
                .then_some(root(*item))
        }));
        while let Some(i) = invariant_work.pop() {
            if std::mem::replace(&mut invariant[i], true) {
                continue;
            }
            use shape::Shape;
            match shapes.head(i) {
                Shape::Arrow(a, b) => invariant_work.extend([root(a), root(b)]),
                Shape::List(item) => invariant_work.push(root(item)),
                Shape::Variant((_, item)) => invariant_work.push(root(*item)),
                Shape::Product(fields) => invariant_work.extend(fields.values().map(|&j| root(j))),
                Shape::Unknown | Shape::Conflict => (),
            }
            invariant_work.extend_from_slice(&edges[i].incoming);
        }

        let mut demanded = vec![false; self.ports.len()];
        let mut demands: Vec<_> = self
            .ports
            .iter()
            .enumerate()
            .filter(|(i, p)| p.upper.is_some() || !self.leaf(*i))
            .map(|(i, _)| root(i))
            .collect();
        demands.extend(self.tuple_reads.iter().map(|&i| root(i)));
        for i in edges.closure(demands, |row| &row.incoming) {
            demanded[i] = true;
        }
        // A blocked region must remain intact. In particular a later
        // consumer must not rely on an earlier join being cut if an
        // invariant position or explicit demand forbids that cut.
        blocked.extend(
            separate.iter().enumerate().filter_map(|(i, &separate)| {
                (separate && (invariant[i] || demanded[i])).then_some(i)
            }),
        );
        let mut decline = vec![false; self.ports.len()];
        while let Some(i) = blocked.pop() {
            if !std::mem::replace(&mut decline[i], true) {
                blocked.extend_from_slice(&edges[i].incoming);
                blocked.extend_from_slice(&edges[i].outgoing);
            }
        }
        self.pending.retain(|&(s, t)| {
            // Unknown aliases and scalar branches use ordinary directed
            // value edges. Boundary::scan follows those edges when it
            // reads the separately retained product lower bounds.
            if joins[t] && separate[root(t)] && !decline[root(t)] && shapes.product(s).is_some() {
                self.product_bounds.entry(t).or_default().push(s);
                false
            } else {
                true
            }
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn tuple(g: &mut Graph, len: usize) -> Id {
        let fields = (0..len).map(|i| (Field::Index(i), g.port())).collect();
        let id = g.port();
        g.product(id, fields, true);
        id
    }

    fn joined(g: &mut Graph) -> (Id, Id, Id) {
        let a = tuple(g, 1);
        let b = tuple(g, 2);
        (a, b, g.join_branch_values(a, b))
    }

    #[test]
    fn a_cycle_disqualifies_an_otherwise_separable_arity_join() {
        let mut g = Graph::default();
        let (a, b, out) = joined(&mut g);
        let mut independent = g.clone();
        independent.split_fixed_product_joins();
        assert_eq!(independent.product_bounds[&out], [a, b]);

        // The cut graph has a separate cycle through an arrow input.
        let input = g.port();
        let output = g.port();
        let row = g.row();
        let arrow = g.arrow(input, output, row);
        g.flow(arrow, input);
        let before = g.pending.clone();
        g.split_fixed_product_joins();
        assert_eq!(g.pending, before);
        assert!(g.product_bounds.is_empty());
    }

    #[test]
    fn independent_arrow_result_shapes_supply_the_covariant_join() {
        let mut g = Graph::default();
        let a = tuple(&mut g, 1);
        let b = tuple(&mut g, 2);
        let input = g.port();
        let row = g.row();
        let source = g.arrow(input, a, row);
        let alias = g.port();
        let receiver = g.arrow(input, alias, row);
        let out = g.join_branch_values(alias, b);
        let mut independent = g.clone();
        independent.split_fixed_product_joins();
        assert!(independent.product_bounds.is_empty());
        assert_eq!(independent.pending, g.pending);
        g.flow(source, receiver);
        assert!(g.default_prefix().is_none());
        g.split_fixed_product_joins();
        assert_eq!(g.product_bounds[&out], [alias, b]);
        assert_eq!(g.pending, [(source, receiver)]);
    }

    #[test]
    fn a_covariant_join_does_not_authorize_an_unrelated_multiple_input() {
        let mut g = Graph::default();
        let a = tuple(&mut g, 1);
        let b = tuple(&mut g, 1);
        let out = g.join_branch_values(a, b);
        let _ = tuple(&mut g, 2);
        let before = g.pending.clone();
        assert!(g.has_fixed_product_join_heads());
        g.split_fixed_product_joins();
        assert!(g.product_bounds.is_empty());
        assert_eq!(g.pending, before);
        assert!(!g.product_bounds.contains_key(&out));

        // Pattern-alternative binders and other incoming edges retain the
        // ordinary shape obligations, even in a graph with branch joins.
        let a = tuple(&mut g, 1);
        let b = tuple(&mut g, 2);
        let other = g.join_values(a, b);
        let before = g.pending.clone();
        g.split_fixed_product_joins();
        assert!(g.product_bounds.is_empty());
        assert_eq!(g.pending, before);
        assert!(!g.product_bounds.contains_key(&other));
    }

    #[test]
    fn explicit_demands_and_invariant_descendants_keep_their_equations() {
        for context in 0..5 {
            let mut g = Graph::default();
            let (_, _, out) = joined(&mut g);
            match context {
                0 => {
                    let demand = g.port();
                    let fields = (0..2).map(|i| (Field::Index(i), g.port())).collect();
                    g.product(demand, fields, false);
                    g.flow(out, demand);
                }
                1 => {
                    // An invariant element nested in a record or tuple.
                    let wrapper = g.port();
                    g.product(wrapper, [(Field::Name("x".into()), out)].into(), true);
                    g.list(wrapper, true);
                }
                2 => {
                    let latent = g.row();
                    let argument = g.arrow(out, out, latent);
                    g.variant(
                        Head {
                            owner: Nominal::Reference,
                            name: "ref".into(),
                            layout: None,
                        },
                        argument,
                        true,
                    );
                }
                3 => {
                    // A nominal with no evidence of covariance.
                    g.variant(
                        Head {
                            owner: Nominal::Enum(0),
                            name: "choice".into(),
                            layout: None,
                        },
                        out,
                        true,
                    );
                }
                _ => {
                    // Positional projection is a demand, even before the
                    // separate projection pass materializes the product.
                    g.tuple_reads.push(out);
                }
            }
            let before = g.pending.clone();
            g.split_fixed_product_joins();
            assert_eq!(g.pending, before, "{context}");
            assert!(g.product_bounds.is_empty(), "{context}");
        }
    }

    #[test]
    fn a_compatible_upstream_record_join_is_not_split_by_its_consumer() {
        let mut g = Graph::default();
        let a = g.port();
        let b = g.port();
        let x = g.port();
        let y = g.port();
        let z = g.port();
        g.product(a, [(Field::Name("x".into()), x)].into(), true);
        g.product(
            b,
            [(Field::Name("x".into()), y), (Field::Name("y".into()), z)].into(),
            true,
        );
        let record = g.join_branch_values(a, b);
        let tuple = tuple(&mut g, 1);
        g.join_branch_values(record, tuple);
        let before = g.pending.clone();
        g.split_fixed_product_joins();
        assert_eq!(g.pending, before);
        assert!(g.product_bounds.is_empty());
    }

    #[test]
    fn a_shared_record_skeleton_does_not_promise_every_producers_fields() {
        let mut g = Graph::default();
        let x = g.port();
        let y = g.port();
        let z = g.port();
        let one = tuple(&mut g, 1);
        let two = tuple(&mut g, 2);
        let a = g.port();
        let b = g.port();
        let c = g.port();
        let field = |name: &str| Field::Name(name.into());
        g.product(a, [(field("x"), x)].into(), true);
        g.product(b, [(field("x"), y), (field("y"), one)].into(), true);
        g.product(c, [(field("x"), z), (field("y"), two)].into(), true);
        // This is not an ordinary arm-result join: the common field
        // promise is only x, even though the skeleton also has y.
        let shared = g.join_values(a, b);
        g.join_branch_values(shared, c);
        let before = g.pending.clone();
        g.split_fixed_product_joins();
        assert_eq!(g.pending, before);
        assert!(g.product_bounds.is_empty());
    }

    #[test]
    fn an_open_sibling_cannot_supply_or_hide_a_disagreement() {
        for disagree in [false, true] {
            let mut g = Graph::default();
            let input = g.port();
            let demand = g.port();
            let k = g.port();
            g.product(demand, [(Field::Name("k".into()), k)].into(), false);
            g.flow(input, demand);
            let other = tuple(&mut g, 2);
            let a = tuple(&mut g, 1);
            let b = tuple(&mut g, if disagree { 2 } else { 1 });
            let left = g.port();
            let right = g.port();
            // At position 0 the record is only a demand, so its
            // difference from the tuple cannot warrant a split.
            g.product(
                left,
                [(Field::Index(0), input), (Field::Index(1), a)].into(),
                true,
            );
            g.product(
                right,
                [(Field::Index(0), other), (Field::Index(1), b)].into(),
                true,
            );
            let out = g.join_branch_values(left, right);
            let before = g.pending.clone();
            g.split_fixed_product_joins();
            if disagree {
                assert_eq!(g.product_bounds[&out], [left, right]);
                assert!(g.pending.contains(&(input, demand)));
            } else {
                assert_eq!(g.pending, before);
                assert!(g.product_bounds.is_empty());
            }
        }
    }

    #[test]
    fn a_shape_learned_only_from_a_demand_is_not_a_supplied_witness() {
        let mut g = Graph::default();
        let input = g.port();
        let demand = g.port();
        let x = g.port();
        g.product(demand, [(Field::Name("x".into()), x)].into(), false);
        g.flow(input, demand);
        let tuple = tuple(&mut g, 1);
        g.join_branch_values(input, tuple);
        let before = g.pending.clone();
        g.split_fixed_product_joins();
        assert_eq!(g.pending, before);
        assert!(g.product_bounds.is_empty());
    }

    #[test]
    fn nested_same_key_products_keep_their_distinct_arity_children() {
        let mut g = Graph::default();
        let a = tuple(&mut g, 1);
        let b = tuple(&mut g, 2);
        let c = g.port();
        let d = g.port();
        g.product(c, [(Field::Name("x".into()), a)].into(), true);
        g.product(d, [(Field::Name("x".into()), b)].into(), true);
        let out = g.join_branch_values(c, d);
        g.split_fixed_product_joins();
        assert_eq!(g.product_bounds[&out], [c, d]);
        assert!(g.pending.is_empty());
    }
}
