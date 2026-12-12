use super::*;
use crate::interval::{
    Base::{Bool, Int},
    Problem, Term,
    Term::{Any, Atom, Hole},
    View,
};

fn arrow(a: Term, b: Term) -> Term {
    Term::Arr(Box::new(a), Box::new(b))
}

// IntervalPairOutputSize.copies. The output tree has 2^depth leaves.
fn copies(depth: u64) -> Problem {
    let mut edges = vec![(Hole(0), Any), (Any, Hole(0))];
    for i in 0..depth {
        let t = arrow(Hole(i), Hole(i));
        edges.extend([(Hole(i + 1), t.clone()), (t, Hole(i + 1))]);
    }
    Problem {
        inequalities: edges,
        ..Problem::default()
    }
}

fn count(s: &Solution) -> usize {
    let Values::Deferred(plan) = &s.values else {
        panic!("expected an indexed solution")
    };
    plan.cache.lock().unwrap().expanded.len()
}

#[test]
fn deep_paths_open_one_constructor_per_level_and_share_siblings() {
    let depth = 4096;
    let s = copies(depth).prepare().unwrap();
    let root = s.get(depth);
    assert_eq!(count(&s), 0);
    let View::Arr(left, right) = root.view() else {
        panic!()
    };
    assert_eq!(count(&s), 1);
    assert!(matches!(left.view(), View::Arr(..)));
    assert_eq!(count(&s), 2);
    assert!(matches!(right.view(), View::Arr(..)));
    assert_eq!(count(&s), 2);
    let mut cursor = root;
    for i in 0..depth {
        let View::Arr(a, b) = cursor.view() else {
            panic!()
        };
        cursor = if i % 2 == 0 { a } else { b };
    }
    assert!(matches!(cursor.view(), View::Any));
    assert_eq!(count(&s), depth as usize);
    assert!(matches!(s.get(u64::MAX).view(), View::Any));
}

#[test]
fn read_order_does_not_change_a_shared_witness() {
    let s = copies(20).prepare().unwrap();
    std::thread::scope(|scope| {
        for neg in [true, false] {
            let s = &s;
            scope.spawn(move || {
                let mut cursor = s.get(20);
                for _ in 0..20 {
                    let View::Arr(a, b) = cursor.view() else {
                        panic!()
                    };
                    cursor = if neg { a } else { b };
                }
                assert!(matches!(cursor.view(), View::Any));
            });
        }
    });
    assert_eq!(count(&s), 20);
}

#[test]
fn invariant_field_resets_both_rows_before_reading_an_argument() {
    let cell = |x: Term| Term::Field("cell".into(), Box::new(x));
    let p = Problem {
        inequalities: vec![
            (Hole(0), arrow(Atom(Int), cell(Hole(1)))),
            (
                Hole(0),
                arrow(Atom(Bool), cell(arrow(Atom(Int), Atom(Bool)))),
            ),
        ],
        invariant: vec!["cell".into()],
    };
    let s = p.prepare().unwrap();
    let View::Arr(arg, result) = s.get(0).view() else {
        panic!()
    };
    assert!(matches!(arg.view(), View::Any));
    let View::Field("cell", value) = result.view() else {
        panic!()
    };
    for ty in [value, s.get(1)] {
        let View::Arr(a, b) = ty.view() else { panic!() };
        assert!(matches!(a.view(), View::Atom(Int)));
        assert!(matches!(b.view(), View::Atom(Bool)));
    }
}

#[test]
fn empty_and_rejected_queries_are_distinct_before_any_read() {
    assert!(matches!(
        Problem::default().prepare().unwrap().get(5).view(),
        View::Any
    ));
    for inequalities in [
        vec![(Atom(Int), Atom(Bool))],
        vec![(Hole(0), arrow(Any, Hole(0)))],
    ] {
        assert!(
            Problem {
                inequalities,
                ..Problem::default()
            }
            .prepare()
            .is_none()
        );
    }
}
