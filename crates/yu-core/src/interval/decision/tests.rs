use crate::interval::{
    Base::{Bool, Int},
    Problem, Term,
    Term::{Any, Atom, Hole},
};

fn arrow(a: Term, b: Term) -> Term {
    Term::Arr(Box::new(a), Box::new(b))
}

fn cell(x: Term) -> Term {
    Term::Field("cell".into(), Box::new(x))
}

fn check(p: &Problem, expected: bool) {
    assert_eq!(p.is_satisfiable(), expected, "{p:?}");
    assert_eq!(p.solve().is_some(), expected, "{p:?}");
}

#[test]
fn new_invariant_edge_meets_an_already_processed_joint_pair() {
    let mut p = Problem {
        inequalities: vec![
            (Hole(0), arrow(Atom(Int), cell(Hole(1)))),
            (Hole(0), arrow(Atom(Bool), cell(Atom(Int)))),
            (Hole(2), arrow(Any, Hole(1))),
            (Hole(2), arrow(Any, Atom(Bool))),
        ],
        ..Problem::default()
    };
    // The second pair of arrows requires a common lower bound for
    // $1 and Bool. Only invariance of the first pair forces $1 = Int.
    check(&p, true);
    p.invariant.push("cell".into());
    for _ in 0..4 {
        check(&p, false);
        p.inequalities.rotate_left(1);
    }
}

#[test]
fn sharing_a_rigid_lower_arrow_still_checks_decomposed_results() {
    let mut p = Problem {
        inequalities: vec![
            (arrow(Any, Hole(1)), Hole(0)),
            (Hole(0), arrow(Atom(Bool), Atom(Int))),
            (Hole(0), arrow(Atom(Int), Any)),
        ],
        ..Problem::default()
    };
    check(&p, true);
    p.inequalities.push((Atom(Bool), Hole(1)));
    check(&p, false);
}

#[test]
fn nested_forks_agree_with_materialized_assignments() {
    let arguments = [Any, Atom(Int), Atom(Bool), Hole(0), Hole(1), cell(Hole(1))];
    for invariant in [vec![], vec![String::from("cell")]] {
        for a in &arguments {
            for b in &arguments {
                for c in &arguments {
                    let p = Problem {
                        inequalities: vec![
                            (Hole(0), arrow(a.clone(), cell(b.clone()))),
                            (Hole(0), arrow(Atom(Int), cell(c.clone()))),
                            (Hole(1), a.clone()),
                        ],
                        invariant: invariant.clone(),
                    };
                    assert_eq!(p.is_satisfiable(), p.solve().is_some(), "{p:?}");
                }
            }
        }
    }
}

#[test]
fn a_negative_cycle_requires_a_lower_arrow() {
    let mut p = Problem {
        inequalities: vec![(Hole(0), arrow(Hole(0), Any))],
        ..Problem::default()
    };
    check(&p, true);
    p.inequalities.push((arrow(Hole(0), Any), Hole(0)));
    check(&p, false);
}

#[test]
fn forced_top_is_checked_after_invariant_closure() {
    let mut p = Problem {
        inequalities: vec![(Any, Hole(0)), (cell(Atom(Int)), cell(Hole(0)))],
        ..Problem::default()
    };
    check(&p, true);
    p.invariant.push("cell".into());
    check(&p, false);
}

#[test]
fn shared_branches_terminate_without_unfolding_the_output_tree() {
    // A shallow input encodes a binary tree of exponential unfolded
    // size. Follow the shared subgraph without recursing on the stack.
    let depth = 4096;
    let mut p = Problem {
        inequalities: (0..depth)
            .flat_map(|i| {
                let node = arrow(Hole(i + 1), Hole(i + 1));
                [(Hole(i), node.clone()), (node, Hole(i))]
            })
            .collect(),
        ..Problem::default()
    };
    assert!(p.is_satisfiable());
    p.inequalities.push((Hole(depth), Hole(0)));
    assert!(!p.is_satisfiable());
}
