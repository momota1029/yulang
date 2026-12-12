use yu_core::mono::Entry::{self, BoolBool, BoolInt, IntBool, IntInt};
use yu_core::mono::Value;
use yu_core::mono::predict::{
    Expression::{Bind, Literal, Var},
    Prediction::{Ambiguous, Fixed, Impossible},
    Statement::{Invoke, Let, Unknown},
    predict, select,
};

fn identity(entry: Entry) -> bool {
    matches!(entry, IntInt(_) | BoolBool(_))
}

#[test]
fn alternating_calls_pay_only_four_singleton_queries_and_one_joint_check() {
    let body = (0..100_000)
        .map(|i| {
            Invoke(
                i,
                42,
                if i % 2 == 0 {
                    Literal(Value::Bit(true))
                } else {
                    Literal(Value::Num(0.into()))
                },
            )
        })
        .collect::<Vec<_>>();
    let mut queries = Vec::new();
    let mut checks = 0;
    let (route, witness) = select(
        &body,
        |s| {
            queries.push(s);
            identity(s)
        },
        |_| unreachable!(),
        |candidate| {
            checks += 1;
            Some(candidate.len())
        },
    )
    .unwrap();
    assert_eq!(
        queries,
        [IntInt(42), IntBool(42), BoolInt(42), BoolBool(42)]
    );
    assert_eq!(checks, 1);
    assert_eq!(witness, body.len());
    assert!(
        route
            .as_chunks::<2>()
            .0
            .iter()
            .all(|pair| *pair == [BoolBool(42), IntInt(42)])
    );
}

#[test]
fn a_shared_capture_can_rule_out_the_unique_candidate() {
    let body = [
        Invoke(4, 0, Literal(Value::Bit(true))),
        Invoke(5, 0, Literal(Value::Num(0.into()))),
    ];
    let mut attempted = false;
    let result = select(
        &body,
        identity,
        |_| unreachable!(),
        |r| {
            attempted = true;
            assert_eq!(r, [BoolBool(0), IntInt(0)]);
            None::<()>
        },
    );
    assert!(attempted);
    assert_eq!(result, None);
}

#[test]
fn lexical_binds_restore_previous_facts_and_invokes_propagate_results() {
    let body = [
        Let(4, Literal(Value::Bit(true))),
        Invoke(
            5,
            7,
            Bind(4, Box::new(Literal(Value::Num(0.into()))), Box::new(Var(4))),
        ),
        Invoke(6, 7, Var(4)),
        Invoke(7, 8, Var(5)),
        Invoke(8, 7, Var(7)),
    ];
    let mut probes = 0;
    let prediction = predict(&body, |s| {
        probes += 1;
        matches!(s, IntInt(7) | BoolBool(7) | IntBool(8))
    });
    assert_eq!(
        prediction,
        Fixed(vec![IntInt(7), BoolBool(7), IntBool(8), BoolBool(7)])
    );
    assert_eq!(probes, 8);
}

#[test]
fn shadowing_by_an_application_or_an_unknown_alias_forgets_the_old_shape() {
    for shadow in [Unknown(4), Let(4, Var(99))] {
        assert_eq!(
            predict(
                &[
                    Let(4, Literal(Value::Bit(true))),
                    shadow,
                    Invoke(5, 7, Var(4))
                ],
                identity
            ),
            Ambiguous
        );
    }
}

#[test]
fn an_unknown_input_can_be_forced_by_the_callee() {
    let body = [Invoke(4, 7, Var(0))];
    assert_eq!(predict(&body, |s| s == BoolInt(7)), Fixed(vec![BoolInt(7)]));
    assert_eq!(predict(&body, |_| false), Impossible);
}

#[test]
fn a_missing_choice_skips_the_joint_check() {
    let r = select::<()>(
        &[Invoke(4, 7, Literal(Value::Bit(true)))],
        |s| s == IntInt(7),
        |_| unreachable!(),
        |_| unreachable!(),
    );
    assert_eq!(r, None);
}

#[test]
fn ambiguity_keeps_the_first_full_witness_and_occurrence_order() {
    let body = [
        Invoke(4, 0, Literal(Value::Num(0.into()))),
        Invoke(5, 1, Var(4)),
    ];
    let accepted = [vec![IntInt(0), IntBool(1)], vec![IntBool(0), BoolBool(1)]];
    let result = select(
        &body,
        |s| accepted.iter().any(|r| r.contains(&s)),
        |p| accepted.iter().any(|r| r.starts_with(p)),
        |p| accepted.iter().position(|r| r == p),
    );
    assert_eq!(result, Some((accepted[0].clone(), 0)));
}
