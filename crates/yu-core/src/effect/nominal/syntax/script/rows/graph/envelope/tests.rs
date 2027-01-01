use super::*;
use std::cell::Cell;

thread_local! {
    pub(super) static DISABLED: Cell<bool> = const { Cell::new(false) };
    static MODELS: Cell<usize> = const { Cell::new(0) };
    pub(super) static WRITES: Cell<usize> = const { Cell::new(0) };
}

pub(super) fn observe() {
    MODELS.update(|n| n + 1);
}

#[test]
fn model_preserves_the_direction_of_leaf_edges() {
    let mut g = Graph::default();
    let (s, t) = (g.port(), g.port());
    let a = g.list(s, true);
    let b = g.list(t, false);
    g.flow(a, b);
    let c = g.port();
    g.flow(s, c);
    let frame = Envelope::build(&g).unwrap();
    assert!(frame.shapes.unstructured(t));
    assert_eq!(g.solve(), Some(true));
    assert!(g.before[c].contains(&s));
    assert!(!g.before[s].contains(&c));
}

fn nested(depth: usize) -> Graph {
    let mut g = Graph::default();
    let mut xs = g.port();
    for _ in 0..depth {
        xs = g.list(xs, true);
    }
    for _ in 0..depth {
        let item = g.port();
        g.elements.push((xs, None, item));
        xs = item;
    }
    g
}

fn check_observations(mut g: Graph) {
    let mut old = g.clone();
    let mut classes = old.initial_shapes();
    classes
        .close_stream(old.pending.iter().copied(), &old.spreads)
        .unwrap();
    old.resolve_elements(&mut classes).unwrap();

    let plan = Envelope::build(&g).unwrap();
    let shapes = plan.install(&mut g);
    assert_eq!(g.pending, old.pending);
    assert_eq!(
        g.list_pairs().collect::<PortMap<_>>(),
        old.list_pairs().collect::<PortMap<_>>()
    );
    assert_eq!(g.sequence_consumers, old.sequence_consumers);
    assert_eq!(g.reads, old.reads);
    let pending = |g: &Graph| {
        g.elements
            .iter()
            .map(|&(s, _, t)| (s, t))
            .collect::<Vec<_>>()
    };
    assert_eq!(pending(&g), pending(&old));
    for i in 0..g.ports.len() {
        assert_eq!(classes.representative(i), shapes.representative(i));
        assert_eq!(classes.list(i), shapes.list(i));
        assert_eq!(g.ports[i].upper, old.ports[i].upper);
    }
}

#[test]
fn a_reader_can_be_woken_by_another_read_in_any_order() {
    for n in 1..=12 {
        let mut g = nested(n);
        for _ in 0..n {
            check_observations(g.clone());
            g.elements.rotate_left(1);
        }
        g.elements.reverse();
        check_observations(g);
    }
    let mut g = nested(4096);
    g.elements.reverse();
    let frame = Envelope::build(&g).unwrap();
    frame.install(&mut g);
    assert!(g.elements.is_empty());
}

#[test]
fn cycles_before_and_after_reader_resumption_both_discard_the_model() {
    for n in 1..=12 {
        for before in [false, true] {
            let mut g = nested(n);
            let list = g.elements[0].0;
            if before {
                g.flow(list, 0);
            } else {
                // Only the final observation equates the bottom item
                // with its enclosing list, after all readers wake.
                g.elements.last_mut().unwrap().2 = list;
                let mut first = g.initial_shapes();
                first
                    .close_stream(g.pending.iter().copied(), &g.spreads)
                    .unwrap();
            }
            g.elements.reverse();
            assert!(Envelope::build(&g).is_none());
            compare(g);
        }
    }
}

#[test]
fn merging_waiters_preserves_source_order_and_unrelated_demands() {
    let mut g = Graph::default();
    let (a, b, c, d) = (g.port(), g.port(), g.port(), g.port());
    let leaf = g.port();
    let fixed = g.list(leaf, true);
    let xs = g.list(a, true);
    let ys = g.list(c, true);
    let zs = g.list(fixed, true);
    for input in [a, b, c, d, c, a, b] {
        let item = g.port();
        g.elements.push((input, None, item));
    }
    // The first two reads merge suspended buckets. The last one
    // makes all of a,b,c ready in the same wave, leaving d open.
    g.elements
        .extend([(xs, None, b), (ys, None, b), (zs, None, a)]);
    check_observations(g);
}

fn compare(g: Graph) {
    let mut baseline = g.clone();
    DISABLED.set(true);
    let prior = baseline.solve();
    DISABLED.set(false);
    let mut current = g;
    assert_eq!(current.solve(), prior);
    same_graph(&current, &baseline);
}

pub(super) fn same_graph(current: &Graph, baseline: &Graph) {
    assert_eq!(current.ports.len(), baseline.ports.len());
    assert_eq!(current.pending, baseline.pending);
    assert_eq!(current.product_bounds, baseline.product_bounds);
    assert_eq!(
        current.list_pairs().collect::<PortMap<_>>(),
        baseline.list_pairs().collect::<PortMap<_>>()
    );
    assert_eq!(current.sequence_consumers, baseline.sequence_consumers);
    for (i, (a, b)) in current.ports.iter().zip(baseline.ports.iter()).enumerate() {
        assert_eq!(a.upper, b.upper);
        assert_eq!(a.lower, b.lower);
        assert_eq!(current.before[i], baseline.before[i]);
    }
}

// Every directed edge of three vertices, both ways around cycles,
// under arbitrary combinations of missing, scalar and list evidence.
#[test]
fn directed_subsets_share_only_compatible_skeletons() {
    MODELS.take();
    for heads in 0..27 {
        for mask in 0..64 {
            let mut g = Graph::default();
            let ids = [g.port(), g.port(), g.port()];
            for (i, id) in ids.into_iter().enumerate() {
                match heads / 3usize.pow(i as u32) % 3 {
                    0 => (),
                    1 => g.supply(id, Bound::scalar(Base::Int)),
                    _ => {
                        let item = g.port();
                        g.bind_list(id, item, true);
                    }
                }
                for (k, target) in ids.iter().filter(|&&j| j != id).enumerate() {
                    if mask & (1 << (2 * i + k)) != 0 {
                        g.flow(id, *target);
                    }
                }
            }
            g.note_branch_join(ids[2]);
            let element = g.port();
            g.elements.push((ids[1], None, element));
            compare(g);
        }
    }
    assert!(MODELS.take() > 0);
}

#[test]
fn shared_outer_head_does_not_close_open_nominal_arguments() {
    let mut g = Graph::default();
    let output = g.port();
    for _ in 0..2 {
        let param = g.port();
        let item = g.list(param, true);
        let value = g.variant(
            Head {
                owner: Nominal::Enum(1),
                name: "box".into(),
                layout: None,
            },
            item,
            true,
        );
        g.flow(value, output);
    }
    assert!(Envelope::build(&g).is_none());
    compare(g);
}

fn record(g: &mut Graph) -> Id {
    let id = g.port();
    let x = g.literal(Bound::scalar(Base::Int));
    g.product(id, [(Field::Name("x".into()), x)].into(), true);
    id
}

#[test]
fn only_an_open_formal_of_the_join_class_can_mark_a_product() {
    for mode in 0..4 {
        let mut g = Graph::default();
        let (outer, input, alias) = (g.port(), g.port(), g.port());
        let (x, y, other) = (record(&mut g), record(&mut g), record(&mut g));
        let z = match mode {
            0 => {
                g.flow(other, input);
                y
            }
            1 => {
                g.flow(input, alias);
                alias
            }
            2 => {
                let xs = g.list(input, true);
                g.elements.push((xs, None, alias));
                alias
            }
            _ => {
                g.flow(other, input);
                // A callback outside the member chain cannot mark a join.
                let latent = g.row();
                g.arrow(alias, y, latent);
                alias
            }
        };
        let join = g.join_branch_values(x, z);
        let (r, s) = (g.row(), g.row());
        let second = g.arrow(input, join, s);
        let first = g.arrow(outer, second, r);
        g.members.extend([first, second]);
        assert_eq!(Envelope::build(&g).is_some(), matches!(mode, 0 | 3));
        compare(g);
    }
}

#[test]
fn compare_products_and_delayed_scalar_equality_under_every_edge_direction() {
    let mut covered = 0;
    for input in 0..4 {
        for mask in 0..256 {
            let mut g = Graph::default();
            let x = record(&mut g);
            let y = record(&mut g);
            let join = g.join_branch_values(x, y);
            let nodes = [join, g.port(), g.port(), g.port()];
            for i in 0..4 {
                let (s, t) = (nodes[i], nodes[(i + 1) % 4]);
                if mask & (1 << i) != 0 {
                    g.flow(s, t);
                }
                if mask & (16 << i) != 0 {
                    g.flow(t, s);
                }
            }
            let row = g.row();
            let function = g.arrow(nodes[input], join, row);
            g.members.push(function);
            let source = g.literal(Bound::scalar(Base::Int));
            let demand = g.port();
            g.alternative(source, demand);
            let carrier = g.port();
            g.flow(demand, carrier);
            g.flow(source, carrier);
            g.request(carrier, carrier, Arithmetic::Eq);
            covered += usize::from(Envelope::build(&g).is_some());
            compare(g);
        }
    }
    assert!(covered > 0 && covered < 1024);
}

// A closed literal query consumes no edge and introduces no new
// alternative. Check the underlying statement as well as the solution.
fn literal(g: &Graph) {
    let option_fields = g.option_owner.is_some() && g.variants.len() >= 2;
    let mut compare = g.clone();
    assert!(!compare.literal_alternatives(option_fields));
    assert_eq!(g.pending, compare.pending);
    assert_eq!(g.defaults.len(), compare.defaults.len());
    assert_eq!(g.ports.len(), compare.ports.len());
    assert!(
        g.ports
            .iter()
            .zip(compare.ports.iter())
            .all(|(a, b)| a.joined_items() == b.joined_items())
    );
}

#[test]
fn literals_reuse_only_the_unmodified_cut() {
    let mut covered = 0;
    let mut separated = 0;
    for heads in 0..64 {
        for mode in 0..8 {
            let mut g = Graph::default();
            let (a, b) = (g.literal_center(), g.literal_center());
            let (xs, ys) = (g.list(a, true), g.list(b, true));
            let result = g.join_branch_values(xs, ys);
            let z = g.port();
            for (i, target) in [a, b, z].into_iter().enumerate() {
                let source = g.port();
                match (heads >> (2 * i)) & 3 {
                    0 => (),
                    1 => g.supply(source, Bound::scalar(Base::Int)),
                    2 => {
                        let child = g.port();
                        g.bind_list(source, child, true);
                    }
                    _ => g.product(source, Product::new(), true),
                }
                g.flow(source, target);
            }
            if mode & 1 != 0 {
                g.elements.push((result, None, z));
            }
            if mode & 2 != 0 {
                g.alternative(z, a);
            }
            if mode & 4 != 0 {
                g.flow(z, b);
            }
            if let Some(model) = Envelope::build(&g)
                && model.covers_literals(&g)
            {
                covered += 1;
                literal(&g);
                assert!(matches!(
                    g.clone().prepare_literals(),
                    Some(ShapeWork::Closed(_))
                ));
            } else {
                separated += 1;
            }
            compare(g);
        }
    }
    assert!(covered > 0 && separated > 0);
}

#[test]
fn a_recursive_element_is_kept_separate() {
    let mut g = Graph::default();
    let input = g.port();
    let item = g.literal_center();
    let _xs = g.list(item, true);
    let nested = g.list(input, true);
    g.flow(input, item);
    g.flow(nested, item);
    assert!(matches!(
        g.clone().prepare_literals(),
        Some(ShapeWork::Separate)
    ));
    assert!(Envelope::build(&g).is_none());
    compare(g);
}

// Same constructors, distinct origins. Cutting the field out of an
// actual branch would lose the correlation with its sibling.
#[test]
fn only_independent_product_fields_can_be_checked_together() {
    for correlated in [false, true] {
        let mut g = Graph::default();
        let (a, b) = (g.literal(Bound::scalar(Base::Int)), g.port());
        let branch = g.join_branch_values(a, b);
        let field = g.port();
        let other = g.port();
        let element = g.literal_center();
        g.list(element, true);
        for value in [field, other] {
            let t = g.port();
            g.product(t, [(Field::Index(0), value)].into(), true);
            g.flow(t, element);
        }
        if correlated {
            let alias = g.port();
            g.flow(branch, alias);
            g.flow(alias, field);
        }
        let model = Envelope::build(&g).unwrap();
        assert_eq!(model.covers_literals(&g), !correlated);
        if !correlated {
            literal(&g);
            assert!(matches!(
                g.clone().prepare_literals(),
                Some(ShapeWork::Closed(_))
            ));
        }
        compare(g);
    }
}

#[test]
fn an_empty_path_to_an_open_branch_is_not_a_proper_cycle() {
    let mut g = Graph::default();
    let (branch, alias, common) = (g.port(), g.port(), g.port());
    let (a, b) = (g.literal_center(), g.literal_center());
    g.list(a, true);
    g.list(b, true);
    g.note_branch_join(branch);
    g.option_owner = Some(0);
    let payload = g.port();
    g.variant(
        Head {
            owner: Nominal::Enum(0),
            name: "opt".into(),
            layout: None,
        },
        payload,
        true,
    );
    g.flow(branch, a);
    g.flow(branch, alias);
    g.flow(common, alias);
    g.flow(common, a);
    let model = Envelope::build(&g).unwrap();
    assert!(model.shapes.unstructured(a));
    assert!(!model.covers_literals(&g));
    assert!(g.clone().literal_alternatives(false));
    assert!(matches!(g.prepare_literals(), Some(ShapeWork::Separate)));
    assert!(!g.pending.contains(&(branch, a)));
    assert_eq!(g.defaults.len(), 1);
}

#[test]
fn replacements_and_aliased_readers_match_the_cut_collector() {
    let mut accepted = 0;
    let mut declined = 0;
    WRITES.take();
    for mask in 0..512 {
        let mut g = Graph::default();
        let (a, b) = (g.literal_center(), g.literal_center());
        let (xs, ys) = (g.list(a, true), g.list(b, true));
        let source = g.port();
        let rhs = g.port();
        let leaf = g.port();
        let index = g.literal(Bound::scalar(Base::Int));
        let written = g.port();
        g.flow(xs, written);
        g.write_element(written, index, rhs, (mask & 1 != 0).then_some(leaf));
        for (i, id) in [source, rhs].into_iter().enumerate() {
            let child = g.port();
            match (mask >> (1 + 2 * i)) & 3 {
                0 => (),
                1 => g.supply(id, Bound::scalar(Base::Int)),
                2 => g.bind_list(id, child, true),
                _ => g.product(id, [(Field::Index(0), child)].into(), true),
            }
        }
        g.flow(source, a);
        g.flow(leaf, b);
        if mask & 32 != 0 {
            g.elements.push((ys, None, rhs));
        }
        if mask & 64 != 0 {
            g.flow(ys, written);
        }
        if mask & 128 != 0 {
            g.alternative(leaf, rhs);
        }
        if mask & 256 != 0 {
            g.note_branch_join(a);
        }
        if let Some(model) = Envelope::build(&g)
            && model.covers_literals(&g)
        {
            accepted += 1;
            literal(&g);
        } else {
            declined += 1;
        }
        // The old closure can serve the independent cut. It must
        // never be returned as a closure of the write itself.
        match g.clone().prepare_literals() {
            Some(ShapeWork::BeforeWrites(_)) => assert!(Envelope::build(&g).is_some()),
            None => (),
            _ => panic!("uncut write model"),
        }
        compare(g);
    }
    assert!(accepted > 0 && declined > 0);
    assert!(WRITES.get() > 0);
}

#[test]
fn aligned_receiver_and_absence_witnesses_match_both_arrow_polarities() {
    let mut observed = [0usize; 3];
    for heads in 0..64 {
        for mask in 0..64 {
            let mut g = Graph::default();
            let ids = [g.port(), g.port(), g.port()];
            for (i, &x) in ids.iter().enumerate() {
                match heads >> (2 * i) & 3 {
                    0 => (),
                    1 => g.supply(x, Bound::scalar(Base::Str)),
                    2 => {
                        let child = g.port();
                        g.bind_list(x, child, true);
                    }
                    _ => {
                        let field = g.port();
                        g.product(x, [(Field::Name("x".into()), field)].into(), true);
                    }
                }
            }
            for (i, &x) in ids.iter().enumerate() {
                let y = ids[(i + 1) % 3];
                if mask & (1 << (2 * i)) != 0 {
                    g.flow(x, y);
                }
                if mask & (2 << (2 * i)) != 0 {
                    let (r, s, z) = (g.row(), g.row(), g.port());
                    let (a, b) = if i % 2 == 0 {
                        (g.arrow(x, z, r), g.arrow(y, z, s))
                    } else {
                        (g.arrow(z, x, r), g.arrow(z, y, s))
                    };
                    g.flow(a, b);
                }
            }
            let cut = ReceiverCut::default();
            let Some(early) = g.receiver_support(&cut) else {
                continue;
            };
            let mut probe = g.decision_probe();
            if probe.solve() != Some(true) {
                continue;
            }
            for i in ids {
                if early.open(i) {
                    observed[0] += 1;
                    assert!(probe.receiver_facts().empty_receiver(i));
                } else if early.collection(i) == Some(Collection::List) {
                    observed[1] += 1;
                    assert_eq!(probe.collection(i), Some(Collection::List));
                } else if early.record(&g, i) {
                    observed[2] += 1;
                    assert!(probe.products.contains_key(&i));
                }
            }
        }
    }
    assert!(observed.iter().all(|&n| n > 100), "{observed:?}");
}

#[test]
fn absence_does_not_cross_a_write_or_an_unresolved_element() {
    let mut g = Graph::default();
    let (xs, x) = (g.port(), g.port());
    assert!(
        g.receiver_support(&ReceiverCut::default())
            .unwrap()
            .open(xs)
    );
    g.elements.push((xs, None, x));
    assert!(g.receiver_support(&ReceiverCut::default()).is_none());
    g.elements.clear();
    let item = g.port();
    g.bind_list(xs, item, true);
    g.write_element(xs, item, x, None);
    assert!(g.receiver_support(&ReceiverCut::default()).is_none());
}

#[test]
fn a_key_cap_and_an_earlier_edge_can_supply_an_upper_bound() {
    let mut g = Graph::default();
    let (xs, x, key, alias, other) = (g.port(), g.port(), g.port(), g.port(), g.port());
    g.bind_list(xs, x, true);
    g.elements.push((
        xs,
        Some(Selector {
            collection: false,
            explicit: false,
            consumed: Box::default(),
            member: None,
            port: key,
            rows: Vec::new(),
            declaration: None,
        }),
        x,
    ));
    let cut = ReceiverCut::default();
    let early = g.receiver_support(&cut).unwrap();
    assert!(early.open(other));
    assert!(!early.open(key));
    assert!(early.open(alias));
    g.before.push(key, alias);
    let cut = ReceiverCut::default();
    let early = g.receiver_support(&cut).unwrap();
    assert!(!early.open(alias));
    let mut probe = g.decision_probe();
    assert_eq!(probe.solve(), Some(true));
    for i in [key, alias] {
        assert_eq!(probe.ports[i].upper, Some(Bound::scalar(Base::Int)));
    }
}

#[test]
fn a_write_cannot_seed_a_read_wave_early_or_hide_a_range_key() {
    let mut g = Graph::default();
    let (item, receiver, key, rhs) = (g.port(), g.port(), g.port(), g.port());
    let inner = g.list(item, true);
    let outer = g.list(inner, true);
    g.elements.push((outer, None, receiver));
    g.write_element(receiver, key, rhs, None);
    let model = Envelope::build(&g).unwrap();
    assert!(model.shapes.list(receiver).is_some());
    assert!(!model.independent_writes(&g));
    compare(g.clone());

    g.flow(inner, receiver);
    assert!(Envelope::build(&g).unwrap().independent_writes(&g));
    let k = g.port();
    let (r, s) = (g.row(), g.row());
    let a = g.arrow(key, rhs, r);
    let b = g.arrow(k, rhs, s);
    g.flow(a, b);
    for upper in [false, true] {
        let mut probe = g.clone();
        if upper {
            probe.require(k, Bound::RANGE);
        } else {
            probe.supply(k, Bound::RANGE);
        }
        let model = Envelope::build(&probe).unwrap();
        assert!(!model.independent_writes(&probe));
        compare(probe);
    }
}

#[test]
fn writes_through_aliased_cells_and_arrow_polarities_keep_the_original_edges() {
    WRITES.take();
    for bits in 0..2048 {
        let mut g = Graph::default();
        let a = g.literal(Bound::scalar(Base::Int));
        let b = g.port();
        let c = g.port();
        let seq = |kind| {
            if kind {
                Container::Array
            } else {
                Container::List
            }
        };
        let xs = g.sequence(a, true, seq(bits & 1 != 0));
        let ys = g.sequence(b, false, seq(bits & 2 != 0));
        let (x, y) = (g.port(), g.port());
        let (r, s) = (g.row(), g.row());
        let f = g.arrow(x, ys, r);
        let h = g.arrow(xs, y, s);
        if bits & 4 == 0 {
            g.flow(f, h);
        } else {
            g.flow(h, f);
        }
        if bits & 8 != 0 {
            g.flow(x, y);
        }
        if bits & 16 != 0 {
            g.elements.push((xs, None, c));
        }
        let index = g.literal(Bound::scalar(Base::Int));
        let key = if bits & 32 == 0 { g.port() } else { index };
        let item = if bits & 64 == 0 { c } else { a };
        let old = (bits & 128 != 0).then_some(item);
        g.write_element(x, key, b, old);
        g.write_element(if bits & 256 == 0 { x } else { y }, index, item, None);
        if bits & 512 != 0 {
            g.indexed_writes.reverse();
        }
        if bits & 1024 != 0 {
            g.require(a, Bound::scalar(Base::Str));
        }
        compare(g);
    }
    assert!(WRITES.get() > 512);
}

#[test]
fn write_cuts_keep_the_parent_and_retry_from_the_original_equations() {
    for fail in [false, true] {
        let mut g = Graph::default();
        let (a, b, alias) = (g.port(), g.port(), g.port());
        let xs = g.list(a, true);
        let ys = g.list(b, false);
        g.flow(xs, ys);
        g.flow(ys, alias);
        let index = g.literal(Bound::scalar(if fail { Base::Str } else { Base::Int }));
        let rhs = g.literal(Bound::scalar(Base::Int));
        g.write_element(alias, index, rhs, None);

        let initial = g.clone();
        let mut reference = g.clone();
        DISABLED.set(true);
        let expected = reference.solve();
        DISABLED.set(false);
        assert_eq!(expected, Some(!fail));
        let mut open = g.snapshot();
        let mut plan = open.prepare_literals();
        let Some(ShapeWork::BeforeWrites(model)) = &plan else {
            panic!("expected an unmodified write cut")
        };
        assert!(model.independent_writes(&open));
        WRITES.take();
        assert_eq!(
            open.solve_cut_from(plan.as_mut(), &mut None, Some(CutOrigin::Saved(&g))),
            expected
        );
        assert_eq!(WRITES.take(), usize::from(!fail));
        same_graph(&open, &reference);
        same_graph(&g, &initial);

        let mut probe = g.decision_probe();
        let mut ordinary = probe.clone();
        assert_eq!(ordinary.solve(), expected);
        WRITES.take();
        assert_eq!(ReceiverCut::default().solve(&mut probe, &mut g), expected);
        assert_eq!(WRITES.take(), usize::from(!fail));
        assert!(probe.decision_only && probe.probing);
        same_graph(&probe, &ordinary);
        same_graph(&g, &initial);
        assert_eq!(g.indexed_writes.len(), 1);

        // Now the write belongs to a cut with a real continuation.
        let target = g.port();
        g.alternative(rhs, target);
        let mut reference = g.decision_probe();
        let mut probe = g.decision_probe();
        DISABLED.set(true);
        let ordinary = reference.solve();
        DISABLED.set(false);
        assert_eq!(ordinary, expected);
        assert_eq!(ReceiverCut::default().solve(&mut probe, &mut g), ordinary);
        same_graph(&probe, &reference);
        assert_eq!(
            probe.failed_bound.is_some(),
            reference.failed_bound.is_some()
        );
        assert_eq!(
            probe.product_error.is_some(),
            reference.product_error.is_some()
        );
        assert_eq!(
            probe.reference_operator_error.is_some(),
            reference.reference_operator_error.is_some()
        );
        assert_eq!(probe.undeclared.is_some(), reference.undeclared.is_some());
        let defaults = |graph: &Graph| {
            graph
                .defaults
                .iter()
                .map(|d| (d.from, d.to, d.thunk, d.missing.clone()))
                .collect::<Vec<_>>()
        };
        assert_eq!(defaults(&probe), defaults(&reference));
        assert_eq!(defaults(&g), [(rhs, target, false, None)]);
        assert_eq!(g.indexed_writes.len(), 1);
    }
}
