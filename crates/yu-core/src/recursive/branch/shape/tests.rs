use super::{Diagnostic, Error, Expr, Flow, Function, Shape, Slot, resolve};

#[test]
fn local_slots_are_dense_and_private_to_one_frame() {
    let producer = || Function {
        bindings: vec![Expr::Read(0), Expr::Read(1)],
        body: Expr::Read(2),
    };
    let sink = |n| Function {
        bindings: vec![Expr::Call(0, Box::new(Expr::Read(0))), Expr::Read(n)],
        body: Expr::Read(2),
    };
    assert_eq!(resolve(&[producer(), sink(1)]).unwrap(), [Shape::Scalar; 2]);
    for n in [2, 3, usize::MAX] {
        assert_eq!(
            resolve(&[producer(), sink(n)]),
            Err(Diagnostic {
                function: 1,
                error: Error::Unbound(n)
            })
        );
    }
    let leak = Function {
        bindings: Vec::new(),
        body: Expr::Read(1),
    };
    assert_eq!(
        resolve(&[producer(), leak]),
        Err(Diagnostic {
            function: 1,
            error: Error::Unbound(1)
        })
    );
}

const HEADS: [Shape; 4] = [
    Shape::Bottom,
    Shape::Scalar,
    Shape::Named { owner: 0, width: 2 },
    Shape::Named { owner: 1, width: 2 },
];

// Independent specification from UnionHeadEvidence. Each destination
// must have at most one distinct head among all its reachable seeds.
fn expected(edges: &[(usize, usize)], seeds: &[(usize, Shape)]) -> Option<[Shape; 3]> {
    let mut paths = [[false; 3]; 3];
    for (i, row) in paths.iter_mut().enumerate() {
        row[i] = true;
    }
    for &(i, j) in edges {
        paths[i][j] = true;
    }
    for k in 0..3 {
        for i in 0..3 {
            for j in 0..3 {
                paths[i][j] |= paths[i][k] && paths[k][j];
            }
        }
    }
    let mut result = [Shape::Bottom; 3];
    for (j, head) in result.iter_mut().enumerate() {
        for &(i, value) in seeds {
            if paths[i][j] {
                if *head != Shape::Bottom && *head != value {
                    return None;
                }
                *head = value;
            }
        }
    }
    Some(result)
}

fn check(edges: &[(usize, usize)], seeds: &[(usize, Shape)], want: Option<[Shape; 3]>) {
    let mut flow = Flow {
        count: 3,
        slots: (0..3).map(Slot::new).collect(),
        work: seeds.to_vec(),
    };
    for &(i, j) in edges {
        flow.target(i, j).unwrap();
    }
    let mut pops = 0;
    let result = flow.propagate(|| pops += 1);
    assert!(pops <= edges.len() + seeds.len());
    match (result, want) {
        (Ok(got), Some(values)) => assert_eq!(got, values),
        (Err(e), None) => assert_eq!(e.error, Error::Inconsistent),
        mismatch => panic!("{edges:?}, {seeds:?}: {mismatch:?}"),
    }
}

#[test]
fn all_three_slot_graphs_agree_with_reachability_and_the_pop_bound() {
    for graph in 0..512 {
        let edges: Vec<_> = (0..9)
            .filter(|b| graph & (1 << b) != 0)
            .map(|b| (b / 3, b % 3))
            .collect();
        for assignment in 0usize..64 {
            let mut seeds: Vec<_> = (0..3)
                .map(|i| (i, HEADS[(assignment >> (2 * i)) & 3]))
                .filter(|(_, h)| *h != Shape::Bottom)
                .collect();
            let want = expected(&edges, &seeds);
            check(&edges, &seeds, want);
            seeds.reverse();
            seeds.extend_from_within(..);
            let mut repeated = edges.clone();
            repeated.reverse();
            repeated.extend_from_within(..);
            check(&repeated, &seeds, want);
        }
    }
}
