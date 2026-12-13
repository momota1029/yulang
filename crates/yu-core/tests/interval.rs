use yu_core::interval::{
    Base::{Bool, Int, Str},
    Problem, Term,
    Term::{Any, Atom, Hole},
    View,
};

fn field(k: &str, t: Term) -> Term {
    Term::Field(k.into(), Box::new(t))
}

fn arrow(a: Term, b: Term) -> Term {
    Term::Arr(Box::new(a), Box::new(b))
}

fn problem(inequalities: Vec<(Term, Term)>) -> Problem {
    Problem {
        inequalities,
        invariant: Vec::new(),
    }
}

#[test]
fn sparse_variables_share_one_assignment_across_the_system() {
    let mut p = problem(vec![
        (Atom(Int), Hole(u64::MAX)),
        (Hole(u64::MAX), Hole(7)),
        (Hole(7), Atom(Int)),
    ]);
    let s = p.solve().unwrap();
    assert!(matches!(s.get(u64::MAX).view(), View::Atom(Int)));
    assert!(matches!(s.get(7).view(), View::Atom(Int)));
    assert!(matches!(s.get(0).view(), View::Any));
    p.inequalities.push((Hole(7), Atom(Str)));
    assert!(p.solve().is_none());
}

#[test]
fn rigid_any_is_not_a_variable() {
    assert!(problem(vec![(Any, Atom(Bool))]).solve().is_none());
    assert!(problem(vec![(Atom(Int), Any)]).solve().is_some());
    assert!(
        problem(vec![(field("a", Any), field("b", Any))])
            .solve()
            .is_none()
    );
}

#[test]
fn domains_reverse_and_results_preserve_order() {
    let mut p = problem(vec![
        (arrow(Any, Atom(Int)), Hole(1)),
        (Hole(1), arrow(Atom(Bool), Any)),
    ]);
    let s = p.solve().unwrap();
    let View::Arr(arg, out) = s.get(1).view() else {
        panic!("expected an arrow")
    };
    assert!(matches!(arg.view(), View::Any));
    assert!(matches!(out.view(), View::Any));
    p.inequalities.push((Hole(1), arrow(Any, Atom(Bool))));
    assert!(p.solve().is_none());
}

#[test]
fn simultaneous_uppers_inside_an_arrow_force_an_invariant_child() {
    let mut p = problem(vec![
        (Hole(0), arrow(Atom(Int), field("ref", Hole(1)))),
        (Hole(0), arrow(Atom(Bool), field("ref", Atom(Int)))),
    ]);
    p.invariant.push("ref".into());
    let s = p.solve().unwrap();
    assert!(matches!(s.get(1).view(), View::Atom(Int)));
    let View::Arr(_, result) = s.get(0).view() else {
        panic!("expected an arrow")
    };
    let View::Field("ref", child) = result.view() else {
        panic!("expected ref")
    };
    assert!(matches!(child.view(), View::Atom(Int)));
    p.inequalities.push((Atom(Bool), Hole(1)));
    assert!(p.solve().is_none());
    p.invariant.clear();
    assert!(p.solve().is_some());
}

#[test]
fn missing_finite_upper_is_rejected_but_a_recursive_lower_can_widen() {
    let mut p = problem(vec![(field("box", Hole(0)), Hole(0))]);
    assert!(matches!(p.solve().unwrap().get(0).view(), View::Any));
    p.inequalities.push((Hole(0), field("box", Hole(0))));
    assert!(p.solve().is_none());
}

#[test]
fn invariant_child_checks_exact_equality_after_substitution() {
    let mut p = problem(vec![(
        field("cell", field("a", Atom(Str))),
        field("cell", field("a", Any)),
    )]);
    assert!(p.solve().is_some());
    p.invariant.push("cell".into());
    assert!(p.solve().is_none());
}

#[test]
fn primitive_order_respects_function_variance_and_invariant_fields() {
    use yu_core::interval::Base::{Float, Rat};
    for (from, to) in [(Int, Rat), (Int, Float), (Rat, Float)] {
        let p = problem(vec![
            (Atom(from), Hole(1)),
            (Hole(1), Atom(to)),
            (arrow(Atom(to), Atom(from)), arrow(Atom(from), Atom(to))),
        ]);
        assert!(p.is_satisfiable());
        for s in [p.solve(), p.prepare()] {
            let s = s.unwrap();
            let View::Atom(b) = s.get(1).view() else {
                panic!()
            };
            assert!(from.below(b) && b.below(to));
        }
        assert!(!problem(vec![(arrow(Atom(from), Any), arrow(Atom(to), Any))]).is_satisfiable());
        for label in ["", "x", "型"] {
            let mut box_type = problem(vec![(field(label, Atom(from)), field(label, Atom(to)))]);
            assert!(box_type.solve().is_some());
            box_type.invariant.push(label.to_owned());
            assert!(box_type.solve().is_none());
            assert!(box_type.prepare().is_none());
            assert!(!box_type.is_satisfiable());
        }
    }
}
