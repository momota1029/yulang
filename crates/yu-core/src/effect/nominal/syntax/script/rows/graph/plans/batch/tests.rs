use super::*;

// Compare every predecessor, transfer and permission, including those that
// are not printed in the public row. Vary both the graph and the cut set.
#[test]
fn simultaneous_projection_matches_individual_walks() {
    for edges in 0..256 {
        for consumers in 1..8 {
            let mut g = Graph::default();
            for _ in 0..5 {
                g.row();
            }
            // Origins 0 and 1. The other three rows can share a predecessor,
            // bypass a test, or cycle through a test or the output itself.
            let optional = [
                (0, 2),
                (1, 2),
                (0, 3),
                (1, 3),
                (2, 3),
                (3, 2),
                (4, 2),
                (0, 4),
            ];
            for (bit, (from, to)) in optional.into_iter().enumerate() {
                if edges & (1 << bit) != 0 {
                    g.include(from, to);
                }
            }
            g.include(2, 4);
            g.include(3, 4);
            let mut b = Boundary::default();
            for src in 0..2 {
                b.tails.insert(src, vec![src]);
                g.grants.insert(
                    src,
                    Grant {
                        permission: if src == 0 {
                            Permission::Only(vec![3, 5])
                        } else {
                            Permission::Glob
                        },
                        ..Grant::default()
                    },
                );
            }
            for site in 2..=4 {
                if consumers & (1 << (site - 2)) != 0 {
                    g.calls
                        .insert(site, (site % 2, Permission::Only(vec![3, site as u64])));
                }
            }
            b.correlate(&g);
            let mut origins = Vec::new();
            let mut sites = Vec::new();
            visit(
                4,
                |i| &g.rows[i],
                |i| {
                    if i < 2 {
                        origins.push(i);
                    }
                    if b.consumers.contains_key(&i) && b.through.contains_key(&i) {
                        sites.push(i);
                    }
                },
            );
            let eligible = origins.len() == 2 && !sites.is_empty();
            let batch = b.batch_plans(&g, 4, &origins, sites);
            assert_eq!(batch.is_some(), eligible);
            if let Some(mut plans) = batch {
                for &src in &origins {
                    assert_eq!(
                        plans.remove(&src),
                        b.plan(&g, src, 4),
                        "edges={edges:08b} consumers={consumers:03b} src={src}"
                    );
                }
                assert!(plans.is_empty());
            }
            let mut expected: Vec<_> = origins
                .into_iter()
                .map(|src| g.returned(src, 4, || b.plan(&g, src, 4)))
                .collect();
            expected.sort();
            assert_eq!(b.row(&g, 4), expected);
        }
    }
}

#[test]
fn intermediate_origins_and_subtractions_keep_individual_paths() {
    let mut g = Graph::default();
    for _ in 0..4 {
        g.row();
    }
    g.include(0, 2);
    g.include(1, 2);
    g.include(2, 3);
    g.calls.insert(2, (0, Permission::Hidden));
    let mut b = Boundary::default();
    for src in 0..2 {
        b.tails.insert(src, vec![src]);
    }
    b.correlate(&g);
    assert!(b.batch_plans(&g, 3, &[0, 1], vec![2]).is_some());
    g.handled.insert(3, vec![(2, 3)]);
    assert!(b.batch_plans(&g, 3, &[0, 1], vec![2]).is_none());
    g.handled.clear();
    g.include(0, 1);
    assert!(b.batch_plans(&g, 3, &[0, 1], vec![2]).is_none());
}
