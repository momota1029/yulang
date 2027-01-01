use super::*;

fn product(g: &mut Graph, width: usize, provided: bool) -> Id {
    let id = g.port();
    let fields = (0..width).map(|i| (Field::Index(i), g.port())).collect();
    g.product(id, fields, provided);
    id
}

#[test]
fn reverse_order_preserves_outer_edges_and_logical_offsets() {
    for width in [1, 4, 32] {
        let mut g = Graph::default();
        let source = product(&mut g, width, true);
        let target = product(&mut g, width, false);
        let path = [source, g.port(), g.port(), g.port(), target];
        for pair in path.windows(2).rev() {
            g.flow(pair[0], pair[1]);
        }
        let offset = g.ports.len();
        let budget = g.structural_budget();
        assert_eq!(g.prepare_shapes(None), Some(true));
        assert_eq!(g.ports.len(), offset + width);
        assert_eq!(g.structural_budget(), budget + 12 * width);
        assert_eq!(g.logical_id(offset), offset);
        assert_eq!(g.logical_id(offset + width), offset + 3 * width);
        for edge in path.windows(2) {
            assert_eq!(&g.product_inputs[&edge[1]][..], &[edge[0]]);
        }
        for &id in &path[1..4] {
            assert!(g.products[&path[1]].shares_table(&g.products[&id]));
            assert!(!g.products[&source].shares_table(&g.products[&id]));
            assert!(!g.products[&target].shares_table(&g.products[&id]));
            for (key, &child) in &g.products[&id] {
                assert_eq!(g.before[child], [g.products[&source][key]]);
                assert_eq!(g.before[g.products[&target][key]], [child]);
            }
        }
    }
}

#[test]
fn every_directed_four_vertex_graph_preserves_paths_to_and_from_public_fields() {
    // Two public products and two potentially private endpoints. Keep
    // cycles, fan-in, fan-out and every combination of the three.
    let pairs = (0..4)
        .flat_map(|i| (0..4).filter(move |&j| j != i).map(move |j| (i, j)))
        .collect::<Vec<_>>();
    let mut cuts = 0;
    for mask in 0..1usize << pairs.len() {
        let mut g = Graph::default();
        let ids = [
            product(&mut g, 1, true),
            product(&mut g, 1, false),
            g.port(),
            g.port(),
        ];
        let mut reachable = [[false; 4]; 4];
        for (bit, &(i, j)) in pairs.iter().enumerate() {
            if mask & (1 << bit) != 0 {
                g.flow(ids[i], ids[j]);
                reachable[i][j] = true;
            }
        }
        for k in 0..4 {
            reachable[k][k] = true;
            for i in 0..4 {
                for j in 0..4 {
                    reachable[i][j] |= reachable[i][k] && reachable[k][j];
                }
            }
        }
        assert_eq!(g.prepare_shapes(None), Some(true));
        let field = ids.map(|id| g.products.get(&id).map(|p| p[&Field::Index(0)]));
        if field[2].is_some() && field[2] == field[3] {
            cuts += 1;
        }
        for j in 0..4 {
            let mut seen = PortSet::default();
            let mut todo = Vec::from_iter(field[j]);
            while let Some(to) = todo.pop() {
                if seen.insert(to) {
                    todo.extend_from_slice(&g.before[to]);
                }
            }
            for i in 0..4 {
                if i != j && (i < 2 || j < 2) {
                    assert_eq!(
                        field[i].is_some_and(|id| seen.contains(&id)),
                        reachable[i][j],
                        "mask {mask} path {i} -> {j}"
                    );
                }
            }
        }
    }
    assert!(cuts > 0);
}

#[test]
fn opened_record_requires_an_independent_unwritten_demand() {
    for obstruction in 0..9 {
        let mut g = Graph::default();
        let [s, x, b, a, child, other] = std::array::from_fn(|_| g.port());
        let key = Field::Name("field".to_owned());
        g.product(s, [(key.clone(), a)].into(), true);
        g.product(b, [(key.clone(), child)].into(), false);
        g.opened_products.edit().insert(
            x,
            vec![defaults::OpenedProduct {
                demand: b,
                required: Box::new([key.clone()]),
            }],
        );
        g.flow(s, x);
        g.flow(x, b);
        let mut cap = Bound::scalar(Base::Rat);
        if obstruction == 8 {
            cap.scalars = cap.scalars.join(Union::atom(Base::Int));
        }
        g.require(child, cap);
        match obstruction {
            0 | 8 => (),
            1 => g.flow(other, child),
            2 => g.flow(other, b),
            3 => g.flow(x, other),
            4 => g.product(other, [(key.clone(), child)].into(), true),
            5 => {
                g.field_writes.insert(child);
            }
            6 => g.annotate(child, Bound::NEVER),
            _ => {
                let row = g.row();
                g.arrow(other, x, row);
            }
        }
        assert_eq!(g.prepare_shapes(None), Some(true));
        assert_eq!(
            g.products[&x].shares_table(&g.products[&b]),
            obstruction == 0,
            "case {obstruction}"
        );
        assert_ne!(g.products[&x][&key], a);
    }
}

#[test]
fn sharing_cannot_raise_the_finite_tree_limit() {
    for extra in [0, 1] {
        let mut g = Graph::default();
        let mut from = product(&mut g, TREE_LIMIT / 16, true);
        for _ in 0..16 + extra {
            let to = g.port();
            g.flow(from, to);
            from = to;
        }
        assert_eq!(g.prepare_shapes(None), (extra == 0).then_some(true));
    }
}

#[test]
fn wider_producers_keep_hidden_fields_and_stored_slots_keep_their_own_children() {
    for slot in 0..4 {
        let mut g = Graph::default();
        let [s, x, b, a, child] = std::array::from_fn(|_| g.port());
        let key = |k: &str| Field::Name(k.into());
        g.product(
            s,
            [(key("a"), a), (key("b"), a), (key("c"), a)].into(),
            true,
        );
        g.product(b, [(key("b"), child)].into(), false);
        g.opened_products.edit().insert(
            x,
            vec![defaults::OpenedProduct {
                demand: b,
                required: Box::new([key("b")]),
            }],
        );
        if slot > 0 {
            g.shared.values.insert((0, 0), [x, b, child][slot - 1]);
        }
        g.flow(s, x);
        g.flow(x, b);
        let n = g.ports.len();
        assert_eq!(g.prepare_shapes(None), Some(true));
        let table = &g.products[&x];
        assert_eq!(table.len(), 3);
        assert_eq!(table[&key("b")] == child, slot == 0);
        assert_eq!(g.logical_id(table[&key("a")]), n);
        assert_eq!(g.logical_id(table[&key("c")]), n + 2);
        assert_eq!(g.logical_id(g.ports.len()), n + 3);
    }
}
