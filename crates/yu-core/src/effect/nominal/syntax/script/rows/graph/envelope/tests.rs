use super::*;
use std::cell::Cell;

thread_local! {
    pub(super) static DISABLED: Cell<bool> = const { Cell::new(false) };
    static MODELS: Cell<usize> = const { Cell::new(0) };
}

pub(super) fn observe(_g: &Graph, _shapes: &shape::Classes) {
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
    assert!(g.ports[c].before.contains(&s));
    assert!(!g.ports[s].before.contains(&c));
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
    assert_eq!(g.lists, old.lists);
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
    assert_eq!(current.ports.len(), baseline.ports.len());
    assert_eq!(current.pending, baseline.pending);
    assert_eq!(current.product_bounds, baseline.product_bounds);
    assert_eq!(current.lists, baseline.lists);
    assert_eq!(current.sequence_consumers, baseline.sequence_consumers);
    for (a, b) in current.ports.iter().zip(baseline.ports.iter()) {
        assert_eq!(a.upper, b.upper);
        assert_eq!(a.lower, b.lower);
        assert_eq!(a.before, b.before);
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
