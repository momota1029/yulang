use yu_core::interval::{
    Base::{Bool, Int},
    Term::{self, Atom, Hole},
    View,
    exports::Exports,
};
use yu_core::mono::{
    Entry::{BoolBool, IntBool, IntInt},
    Scalar, Value,
    client::Client,
    infer,
    predict::{Expression, Statement},
};

fn identity(slot: u64) -> Exports {
    let arrow = || Term::Arr(Box::new(Hole(slot)), Box::new(Hole(slot)));
    Exports {
        required: vec![],
        signatures: [(7, vec![(Hole(0), arrow()), (arrow(), Hole(0))])].into(),
        invariant: vec![],
    }
}

#[test]
fn each_application_gets_fresh_private_variables() {
    let id = identity(1);
    assert!(infer::solve(&id, &[BoolBool(7), IntInt(7)]).is_some());
    assert!(infer::solve(&id, &[IntBool(7)]).is_none());
    assert!(infer::solve(&id, &[IntInt(8)]).is_none());
}

#[test]
fn deciding_a_prefix_preserves_sharing_without_fixing_a_capture() {
    let mut shared = identity(2);
    assert!(infer::available(&shared, &[BoolBool(7)]));
    assert!(infer::available(&shared, &[IntInt(7)]));
    assert!(!infer::available(&shared, &[BoolBool(7), IntInt(7)]));
    assert!(infer::available(&identity(1), &[BoolBool(7), IntInt(7)]));
    assert!(!infer::available(&shared, &[IntInt(8)]));
    shared.required.push((Atom(Bool), Atom(Int)));
    assert!(!infer::available(&shared, &[]));
}

#[test]
fn shared_center_is_returned_as_an_ambient_witness() {
    let id = identity(2);
    let x = infer::solve(&id, &[BoolBool(7)]).unwrap();
    assert!(matches!(x.get(0).view(), View::Atom(Bool)));
    let y = infer::solve(&id, &[IntInt(7)]).unwrap();
    assert!(matches!(y.get(0).view(), View::Atom(Int)));
    assert!(infer::solve(&id, &[BoolBool(7), IntInt(7)]).is_none());
}

#[test]
fn unused_declarations_share_captures_but_have_their_own_local_scope() {
    let mut id = identity(1);
    id.required.push((Hole(1), Atom(Bool)));
    assert!(infer::solve(&id, &[IntInt(7)]).is_some());
    id.required.push((Atom(Int), Hole(1)));
    assert!(infer::solve(&id, &[]).is_none());

    let mut id = identity(2);
    id.required.push((Hole(0), Atom(Bool)));
    assert!(infer::solve(&id, &[BoolBool(7)]).is_some());
    assert!(infer::solve(&id, &[IntInt(7)]).is_none());
}

#[test]
fn repeated_demands_reuse_only_the_same_signature() {
    let body: Vec<_> = (0..100_000)
        .map(|i| {
            Statement::Invoke(
                i,
                7,
                if i % 2 == 0 {
                    Expression::Literal(Value::Num(0.into()))
                } else {
                    Expression::Literal(Value::Bit(true))
                },
            )
        })
        .collect();
    let local = |route: &[_]| Some(route.len());
    let (entries, count, _) = infer::select(&identity(1), &body, local).unwrap();
    assert_eq!(count, body.len());
    assert_eq!(entries[99_999], BoolBool(7));
    assert!(infer::select(&identity(2), &body, local).is_none());
    let client = Client {
        captured: Default::default(),
        body,
        result: 99_999,
    };
    let (actual, ty, _) = client.infer(&identity(1)).unwrap();
    assert_eq!(actual, entries);
    assert_eq!(ty, Scalar::Bool);
}

#[test]
fn numeric_requests_and_scheme_bodies_use_the_same_order() {
    use yu_core::interval::{
        Base::{Float, Rat},
        exports::Demand,
    };
    let request = |input, output| Demand {
        target: 7,
        input,
        output,
    };
    let id = identity(1);
    let widening = [request(Int, Rat), request(Rat, Float)];
    assert!(id.solve(widening).is_some());
    assert!(id.prepare(widening).is_some());
    assert!(!id.is_satisfiable([request(Float, Int)]));
    assert!(!identity(2).is_satisfiable([request(Int, Int), request(Float, Float)]));
}
