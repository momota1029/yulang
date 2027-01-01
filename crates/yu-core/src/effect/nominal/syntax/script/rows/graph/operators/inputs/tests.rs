use super::super::{Arithmetic, Base, Bound, Comparison, UpperDelta};
use super::*;
use crate::recursive::graph::partition;

#[test]
fn every_three_port_slice_keeps_exactly_the_upstream_components() {
    for bits in 0..512 {
        let edges: Vec<Predecessors> = (0..3)
            .map(|i| (0..3).filter(|j| bits & (1 << (3 * i + j)) != 0).collect())
            .collect();
        let full = partition(&edges, std::iter::empty());
        let mut g = Graph::default();
        for row in &edges {
            let id = g.port();
            g.before.extend(id, row.iter().copied());
        }
        for mask in 0..8 {
            let roots = (0..3).filter(|i| mask & (1 << i) != 0);
            let mut inputs = Inputs::empty(&g);
            inputs.collect(&g, roots.clone(), true);
            let mut order = [Id::MAX; 3];
            for (j, &i) in inputs.order.iter().enumerate() {
                order[inputs.entries[i].mark] = j;
            }
            let mut reached = [false; 3];
            for i in roots {
                reached[i] = true;
            }
            for _ in 0..3 {
                for (i, row) in edges.iter().enumerate() {
                    if reached[i] {
                        for &j in row {
                            reached[j] = true;
                        }
                    }
                }
            }
            assert_eq!(
                inputs.visits,
                (0..3)
                    .filter(|&i| reached[i])
                    .map(|i| edges[i].len())
                    .sum::<usize>()
            );
            for (i, &included) in reached.iter().enumerate() {
                if !included {
                    assert_eq!(inputs.entries[i].mark, Id::MAX);
                    continue;
                }
                let group = inputs.entries[i].mark;
                let expected = &full.members[full.index[i]];
                assert_eq!(
                    inputs
                        .entries
                        .rows
                        .iter()
                        .filter(|entry| entry.mark == group)
                        .count(),
                    expected.len()
                );
                assert!(expected.iter().all(|&j| inputs.entries[j].mark == group));
                for &j in &edges[i] {
                    assert!(order[inputs.entries[j].mark] <= order[group]);
                }
            }
        }
    }
}

#[test]
fn an_unrelated_open_parameter_still_starts_upper_propagation() {
    let mut g = Graph::default();
    let source = g.port();
    let input = g.port();
    g.before.push(input, source);
    let cap = Bound::scalar(Base::Int);
    g.require(input, cap);
    let row = g.row();
    let output = g.port();
    let member = g.arrow(input, output, row);
    g.members.push(member);
    let carrier = g.literal(cap);
    g.request(carrier, carrier, Arithmetic::Add);
    assert_eq!(g.resolve_operators(&mut UpperDelta::default()), Some(true));
    assert_eq!(g.ports[source].upper, Some(cap));
    assert!(g.operators.is_empty());
}

#[test]
fn structural_evidence_follows_the_declared_interface_only() {
    for direct in [false, true] {
        let mut g = Graph::default();
        let receiver = g.literal(Bound::scalar(Base::Int));
        let output = g.port();
        let row = g.row();
        let callback = g.arrow(receiver, output, row);
        let source = g.port();
        g.structure_bound(source, callback);
        let alias = g.port();
        g.before.push(alias, source);
        // Only an explicit structural bound on the projection can
        // expose the receiver as an open callback parameter here.
        g.projections.push(if direct { source } else { alias });
        g.request(receiver, receiver, Arithmetic::Add);
        assert_eq!(g.resolve_operators(&mut UpperDelta::default()), Some(true));
        assert_eq!(g.operators.len(), usize::from(direct));
        assert_eq!(&g.before[alias], [source]);
    }
}

#[test]
fn a_joined_division_supplies_a_comparison_in_sparse_and_dense_graphs() {
    for extra in [0, 24] {
        let mut g = Graph::default();
        let a = g.literal(Bound::scalar(Base::Int));
        let b = g.literal(Bound::scalar(Base::Int));
        let input = g.port();
        let out = g.port();
        for _ in 0..extra {
            g.port();
        }
        g.before.extend(input, [a, b]);
        g.request(input, out, Arithmetic::Div);
        g.comparisons.push((out, out, Comparison::Equality));
        assert_eq!(g.resolve_operators(&mut UpperDelta::default()), Some(true));
        assert_eq!(&g.before[input], [a, b]);
        assert_eq!(&g.before[out], [input]);
        assert_eq!(g.ports[out].lower, Bound::scalar(Base::Rat));
        assert_eq!(g.ports[out].upper, Some(Bound::scalar(Base::Float)));
        assert!(g.operators.is_empty());
    }
}

// An independent two-stage oracle. Partition the whole graph including
// virtual edges, then fold the *original* rows in component order. This
// deliberately shares no code with the combined DFS or its transfers.
fn reference(g: &Graph, seeds: &Inputs, division: &[Id]) -> Vec<Evidence> {
    let mut rows: Vec<_> = (0..g.ports.len())
        .map(|i| Predecessors::from_slice(&g.before[i]))
        .collect();
    for (row, &source) in rows.iter_mut().zip(division) {
        if source != Id::MAX {
            row.push(source);
        }
    }
    let components = partition(&rows, std::iter::empty());
    let mut answers = vec![Evidence::default(); rows.len()];
    let numeric = Bound::scalar(Base::Float);
    for (group, ports) in components.members.iter().enumerate() {
        let mut total = Evidence::default();
        for &i in ports {
            total.live |= seeds.entries[i].evidence.live;
            total.structured |= seeds.entries[i].evidence.structured;
            total.lower = total.lower.join(g.ports[i].lower);
            if let Some(&j) = division.get(i)
                && j != Id::MAX
                && components.index[j] != group
            {
                let src = answers[j];
                if !src.live
                    && !src.structured
                    && src.lower != Bound::NEVER
                    && src.lower.meet(numeric) == src.lower
                {
                    total.lower = total.lower.join(src.lower).join(Bound::scalar(Base::Rat));
                } else {
                    total.live = true;
                }
            }
            for &j in &g.before[i] {
                total.lower = total.lower.join(answers[j].lower);
                if !g.ports[i].annotated() {
                    total.live |= answers[j].live;
                    total.structured |= answers[j].structured;
                }
            }
        }
        for &i in ports {
            answers[i] = total;
        }
    }
    answers
}

#[test]
fn composed_exits_match_a_separate_partition_and_fold() {
    for bits in 0u32..512 {
        let mut g = Graph::default();
        for i in 0..3 {
            g.port();
            g.before
                .extend(i, (0..3).filter(|j| bits & (1 << (3 * i + j)) != 0));
        }
        for mode in 0..32 {
            g.ports[0].lower = Bound::scalar(Base::Int);
            g.ports[1].lower = if mode & 1 == 0 {
                Bound::NEVER
            } else {
                Bound::scalar(Base::Str)
            };
            g.ports[2].set_annotated(mode & 2 != 0);
            let mut inputs = Inputs::empty(&g);
            inputs.entries[0].evidence.live = mode & 4 != 0;
            inputs.entries[1].evidence.structured = mode & 8 != 0;
            let division = [Id::MAX, if mode & 16 != 0 { 0 } else { Id::MAX }, 1];
            let expected = reference(&g, &inputs, &division);
            for (i, &from) in division.iter().enumerate() {
                inputs.entries[i].division = from;
            }
            inputs.collect(&g, [2, 0, 1].into_iter(), true);
            assert_eq!(
                inputs.visits,
                bits.count_ones() as usize + 1 + usize::from(mode & 16 != 0)
            );
            assert_eq!(inputs.open, expected.iter().any(|v| v.live));
            for (i, &answer) in expected.iter().enumerate() {
                assert_eq!(inputs.get(i), answer, "edges {bits}, mode {mode}, port {i}");
            }
        }
    }
}

#[test]
fn group_reaches_suppliers_through_newly_selected_divisions() {
    let mut g = Graph::default();
    let (x, y, a, b, c, unrelated) = (g.port(), g.port(), g.port(), g.port(), g.port(), g.port());
    g.request(x, y, Arithmetic::Div);
    g.request(x, x, Arithmetic::Add);
    g.request(c, c, Arithmetic::Mul);
    g.before.extend(a, [y, b]);
    g.before.push(b, a);
    g.before.extend(c, [b, unrelated]);
    g.supply(x, Bound::scalar(Base::Int));
    let mut inputs = Inputs::new(&mut g);
    assert_eq!(inputs.get(c).lower, Bound::scalar(Base::Rat));
    assert!(!inputs.get(c).live);
    assert!(g.before[y].is_empty());
    g.operators.remove(0);
    g.numeric_division(x, y);
    inputs.group(&g);
    for i in [x, y, a, b, c] {
        assert!(inputs.get(i).live);
    }
    assert!(!inputs.get(unrelated).live);
}

#[test]
fn stack_and_edge_visits_are_linear_on_a_deep_cycle() {
    let mut g = Graph::default();
    let n = 32768;
    for i in 0..n {
        g.port();
        g.before.extend(i, [(i + 1) % n, (i + 1) % n]);
    }
    g.supply(n - 1, Bound::scalar(Base::Int));
    let mut inputs = Inputs::empty(&g);
    inputs.collect(&g, 0..n, false);
    assert_eq!(inputs.visits, 2 * n);
    assert!(inputs.order.is_empty());
    assert_eq!(inputs.get(0).lower, Bound::scalar(Base::Int));
    assert_eq!(inputs.entries[0].mark, inputs.entries[n - 1].mark);
}

#[test]
fn a_recycled_slot_is_not_a_hit_in_a_sibling_probe() {
    let mut g = Graph {
        operator_spare: Some(Spare::default()),
        ..Graph::default()
    };
    for _ in 0..4096 {
        g.port();
    }
    let mut first = Inputs::empty(&g);
    first.entries[4095].division = 8;
    first.entries[5].evidence.live = true;
    let index = first.entries.index.as_ptr();
    drop(first);
    let fork = g.snapshot();
    let mut second = Inputs::empty(&fork);
    assert_eq!(second.entries.index.as_ptr(), index);
    assert!(second.entries.rows.is_empty());
    second.entries[7].division = 1;
    second.entries[2].evidence.structured = true;
    assert_eq!(second.entries[4095].division, Id::MAX);
    assert_eq!(second.entries[5].evidence, Evidence::default());
    let mut third = Inputs::empty(&g);
    third.entries[7].division = 4095;
    drop(third);
    assert_eq!(second.entries[7].division, 1);
    assert_eq!(second.entries.rows.len(), 2);
    drop(second);
    let mut sparse = Inputs::empty(&g);
    sparse.collect(&g, [5, 7, 4095].into_iter(), false);
    assert_eq!(sparse.entries.rows.len(), 3);
    assert!(!sparse.open);
    assert_eq!(sparse.visits, 0);
}

#[test]
fn only_the_last_division_at_a_shared_output_is_virtual() {
    let mut g = Graph::default();
    let targets = [g.port(), g.port(), g.port(), g.port()];
    let out = g.port();
    for &from in &targets {
        g.request(from, out, Arithmetic::Div);
    }
    let inputs = Inputs::new(&mut g);
    assert_eq!(&g.before[out], &targets[..3]);
    assert_eq!(inputs.entries[out].division, targets[3]);
    assert_eq!(inputs.visits, 4);
}
