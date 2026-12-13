#![cfg(feature = "syntax")]

use yu_core::{
    effect::nominal::syntax::{
        Cause, Prelude,
        cases::{Function, Site},
    },
    fatal::Exit,
    interval::{
        Base::{Bool, Int, Str},
        Problem,
        Term::{Atom, Hole},
        View,
    },
    mono::{Entry, Value},
};

fn choose() -> Function {
    Prelude::standard()
        .unwrap()
        .case_function("my choose v fallback = case v: nil -> fallback, just x -> x".into())
        .unwrap()
}

fn site(p: u64, arg: u64, target: u64) -> Site {
    Site {
        params: vec![p],
        args: vec![arg],
        target,
    }
}

#[test]
fn expected_results_constrain_inputs_and_share_only_equal_representations() {
    let f = choose();
    let sites = [site(0, 1, 2), site(3, 4, 5), site(0, 1, 6), site(7, 8, 9)];
    let problem = Problem {
        inequalities: vec![
            (Hole(2), Atom(Int)),
            (Hole(5), Atom(Bool)),
            (Hole(7), Atom(Int)),
            (Hole(8), Atom(Int)),
        ],
        invariant: vec![],
    };
    let r = f.infer(&sites, problem).unwrap();
    assert_eq!(r.routes, [Some(0), Some(1), Some(0), Some(0)]);
    assert!(matches!(r.solution.get(0).view(), View::Atom(Int)));
    assert!(matches!(r.solution.get(4).view(), View::Atom(Bool)));
    assert!(matches!(r.solution.get(6).view(), View::Any));
    assert_eq!(r.images.len(), 2);
    assert_eq!(
        r.images[0].code.entries,
        [Entry::IntInt(0), Entry::IntInt(1)]
    );
    assert_eq!(
        r.images[1].code.entries,
        [Entry::BoolBool(0), Entry::BoolBool(1)]
    );
    let mut images = r.images.into_iter();
    let ints = images.next().unwrap().link().unwrap();
    let bits = images.next().unwrap().link().unwrap();
    assert_eq!(
        ints.run(
            f.key("just").unwrap(),
            Some(&Value::Num(55.into())),
            &[Value::Num(0.into())]
        ),
        Ok(Exit::Return(Value::Num(55.into())))
    );
    assert_eq!(
        bits.run(f.key("nil").unwrap(), None, &[Value::Bit(false)]),
        Ok(Exit::Return(Value::Bit(false)))
    );
}

#[test]
fn inconsistent_shared_inputs_reject_the_whole_batch() {
    let base = Problem {
        inequalities: vec![(Hole(2), Atom(Int)), (Hole(5), Atom(Bool))],
        invariant: vec![],
    };
    let f = choose();
    assert_eq!(
        f.infer(&[site(0, 1, 2), site(0, 4, 5)], base)
            .unwrap_err()
            .cause,
        Cause::InconsistentTypes
    );
    let mut wrong = site(0, 1, 2);
    wrong.args.clear();
    assert_eq!(
        f.infer(&[wrong], Problem::default()).unwrap_err().cause,
        Cause::Arity
    );
}

#[test]
fn an_open_or_non_scalar_witness_does_not_reject_a_valid_typing() {
    let sites = [site(0, 1, 2), site(3, 4, 5), site(6, 7, 8)];
    let base = Problem {
        inequalities: vec![(Hole(5), Atom(Str)), (Hole(8), Atom(Bool))],
        invariant: vec![],
    };
    let r = choose().infer(&sites, base).unwrap();
    assert_eq!(r.routes, [None, None, Some(0)]);
    assert_eq!(r.images.len(), 1);
    assert!(matches!(r.solution.get(0).view(), View::Any));
    assert!(matches!(r.solution.get(3).view(), View::Atom(Str)));
}

#[test]
fn constants_and_shadowed_arms_still_contribute_before_projection() {
    let f = Prelude::standard()
        .unwrap()
        .case_function("my pick v = case v: nil -> 7, nil -> false, just x -> x".into())
        .unwrap();
    let s = Site {
        params: vec![0],
        args: vec![],
        target: 1,
    };
    let base = Problem {
        inequalities: vec![(Hole(1), Atom(Int))],
        invariant: vec![],
    };
    assert_eq!(
        f.infer(&[s], base).unwrap_err().cause,
        Cause::InconsistentTypes
    );
}
