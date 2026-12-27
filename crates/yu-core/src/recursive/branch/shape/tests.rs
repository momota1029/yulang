use super::{Diagnostic, Error, Expr, Flow, Function, Shape, resolve};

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
    let mut flow = Flow::new(3, 0);
    for &(i, shape) in seeds {
        flow.seed(i, shape);
    }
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

#[test]
fn nominal_and_scalar_seeds_report_the_first_conflicting_reader() {
    let mut flow = Flow::new(4, 0);
    flow.target(0, 1).unwrap();
    flow.target(0, 2).unwrap();
    flow.target(2, 3).unwrap();
    flow.seed(0, HEADS[2]);
    flow.seed(1, Shape::Scalar);
    flow.seed(3, HEADS[3]);
    // The last seed goes first, then the scalar. The first seed then
    // follows 0 -> 2 -> 3 before it could conflict on the edge 0 -> 1.
    assert_eq!(
        flow.propagate(|| {}),
        Err(Diagnostic {
            function: 3,
            error: Error::Inconsistent
        })
    );
}
