use super::*;

// Reference the independent, per-request DFS, including a producer
// seen at both ends of a diamond and a variable with two alternatives.
fn compare(g: &Graph, reads: &Reads, root: Id) {
    let mut endpoints = outputs::Reading::default();
    let mut waiting = false;
    let mut sources = Vec::new();
    visit(
        root,
        |i| &g.ports[i].before,
        |i| {
            let p = &g.ports[i];
            endpoints.push(p.lower, g.assumed.alternatives.get(i).copied().flatten());
            waiting |= p.waiting(reads.open.contains(&i));
            if g.rigid_source(i) {
                sources.push(i);
            }
        },
    );
    let got = reads.get(g, root);
    assert_eq!(got.reading.greatest, endpoints.greatest);
    assert_eq!(got.reading.exact(), endpoints.exact());
    assert_eq!(got.waiting, waiting);
    match got.rigid {
        Rigid::None => assert!(sources.is_empty()),
        Rigid::One(i) => assert_eq!(sources, [i]),
        Rigid::Many => assert!(sources.len() > 1),
    }
}

#[test]
fn all_three_vertex_graphs_match_flat_reads_in_every_request_order() {
    for mask in 0..512u32 {
        let mut g = Graph::default();
        g.literal(Bound::scalar(Base::Float));
        g.literal(Bound::scalar(Base::Rat));
        g.literal(Bound::UNIT.join(Bound::RANGE));
        g.assumed.alternatives.push(Some(Bound::scalar(Base::Int)));
        g.ports[1].dividing = true;
        g.ports[2].annotated = true;
        g.rigid.extend([(1, 0), (2, 0)]);
        for i in 0..3 {
            for j in 0..3 {
                if mask & (1 << (3 * i + j)) != 0 {
                    g.ports[i].before.push(j);
                }
            }
        }
        for a in 0..3 {
            for b in 0..3 {
                if a == b {
                    continue;
                }
                let reads = Reads::new(HashSet::from([a, 2]));
                for i in [a, b, 3 - a - b, b, a] {
                    compare(&g, &reads, i);
                }
                assert_eq!(reads.table.borrow().edges, mask.count_ones() as usize);
            }
        }
    }
}

#[test]
fn given_needs_one_distinct_origin_even_if_scalar_selection_suspends() {
    let mut g = Graph::default();
    let a = g.rigid(0);
    let b = g.rigid(0);
    let left = g.port();
    let right = g.port();
    let root = g.port();
    g.ports[root].before.extend([left, right]);
    g.ports[left].before.push(a);
    g.ports[right].before.extend([root, a, a]);
    for id in [a, b] {
        g.assumed.inputs.push((
            id,
            17,
            InputKey::Unary,
            Answer {
                value: None,
                height: id,
                rows: Vec::new().into(),
            },
        ));
    }
    {
        let reads = Reads::new(HashSet::from([right]));
        assert!(g.output_range(root, &reads).is_err());
        assert_eq!(
            g.assumed_at(right, 17, InputKey::Unary, &reads)
                .unwrap()
                .height,
            a
        );
        assert!(g.assumed_at(root, 18, InputKey::Unary, &reads).is_none());
    }
    let given = |g: &Graph| g.assumed_at(root, 17, InputKey::Unary, &Reads::default());
    assert!(given(&g).is_some());
    g.ports[left].lower = Bound::scalar(Base::Str);
    assert!(given(&g).is_none());
    g.ports[left].lower = Bound::NEVER;
    g.lists.insert(left, right);
    assert!(given(&g).is_none());
    g.lists.remove(&left);
    g.ports[left].before.push(b);
    assert!(given(&g).is_none());
    assert!(g.output_range(root, &Reads::default()).is_err());
}

#[test]
fn overlapping_prefixes_visit_each_edge_once_and_reopen_on_change() {
    const N: usize = 8192;
    let mut g = Graph::default();
    g.literal(Bound::scalar(Base::Float));
    g.assumed.alternatives.push(Some(Bound::scalar(Base::Int)));
    for i in 1..=N {
        g.port();
        g.ports[i].before.push(i - 1);
    }
    let unrelated = g.port();
    g.ports[unrelated].before.push(unrelated);
    {
        let reads = Reads::default();
        for i in (1..=N).rev() {
            assert_eq!(reads.get(&g, i).reading.exact(), None);
        }
        let table = reads.table.borrow();
        // The unrelated self-loop was never opened.
        assert_eq!(table.edges, N);
    }
    g.ports[1].lower = Bound::scalar(Base::Float);
    assert_eq!(
        g.fixed_scalar_reader(std::iter::empty())(N),
        Some(Base::Float)
    );
    assert_eq!(g.fixed_scalar_reader([1].into_iter())(N), None);
    g.ports[1].annotated = true;
    assert_eq!(g.fixed_scalar_reader([1].into_iter())(N), Some(Base::Float));
}
