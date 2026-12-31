use super::*;

fn op(i: u64) -> Operation {
    Operation {
        parent: 1,
        op: i,
        name: "op".into(),
    }
}

#[test]
fn each_key_reads_only_its_own_reachable_rows() {
    let mut g = Graph::default();
    let mut keys = Vec::new();
    for i in 0..128 {
        let (a, b) = (g.row(), g.row());
        g.emit(op(i), a);
        g.include(a, b);
        if i % 2 == 0 {
            g.repeated_emissions.insert((a, (1, i)));
        }
        keys.push(((1, i), a, b));
    }
    let mut wave = Wave::new(g.rows.len());
    let edges = g.count_edges();
    let projection = g.projected_counts(std::iter::empty());
    for (key, a, b) in keys {
        wave.solve(&g, &edges, key, &[a]);
        assert_eq!(wave.touched, [a, b]);
        for row in [a, b] {
            assert_eq!(projection.operations.contains(&(row, key)), key.1 % 2 == 0);
        }
    }
}

#[test]
fn projections_match_independent_dense_counts_with_shared_sources_and_cycles() {
    for bits in 0..512 {
        let mut g = Graph::default();
        for i in 0..3 {
            g.row();
            g.rows
                .extend(i, (0..3).filter(|&j| bits & (1 << (i * 3 + j)) != 0));
        }
        g.choices.insert(1);
        g.repeated.insert(2);
        g.repeated_emissions.insert((0, (1, 1)));
        for (row, key) in [(2, 0), (0, 1), (1, 2), (0, 0), (1, 2), (0, 3)] {
            g.emit(op(key), row);
        }
        if bits % 2 == 0 {
            g.next = g.route_successors();
        }
        let p = g.projected_counts([0, 1, 1].into_iter());
        assert_eq!(p.tails, g.counts(vec![1, 1, 0]).values);
        for key in [(1, 0), (1, 1), (1, 2), (1, 3)] {
            let dense = g.counts(g.emissions_of(&[key]));
            for (row, &n) in dense.values.iter().enumerate() {
                assert_eq!(
                    p.operations.contains(&(row, key)),
                    n == 2,
                    "bits={bits}, row={row}, key={key:?}"
                );
            }
        }
    }
}
