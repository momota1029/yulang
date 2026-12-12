use yu_core::interval::exports::Exports;
use yu_core::mono::Value;
use yu_core::mono::{
    Entry::{BoolBool, BoolInt, IntBool, IntInt},
    Scalar,
    client::Client,
    predict::{
        Expression::{Add, Bind, Literal, Var, Zero},
        Statement::{self, Invoke, Let, Unknown},
    },
};

fn client(body: Vec<Statement>, result: u64) -> Client {
    Client {
        captured: [(3, Value::Bit(true))].into(),
        body,
        result,
    }
}

#[test]
fn result_and_arguments_use_the_lexically_nearest_binding() {
    let c = client(
        vec![
            Let(1, Literal(Value::Num(0.into()))),
            Invoke(
                2,
                7,
                Bind(1, Box::new(Literal(Value::Bit(true))), Box::new(Var(1))),
            ),
            Let(2, Add(Box::new(Var(2)), Box::new(Var(1)))),
            Invoke(
                2,
                8,
                Bind(
                    3,
                    Box::new(Literal(Value::Num(0.into()))),
                    Box::new(Zero(Box::new(Var(3)))),
                ),
            ),
        ],
        3,
    );
    assert_eq!(c.check(&[BoolInt(7), BoolInt(8)]), Some(Scalar::Bool));
    assert_eq!(c.check(&[BoolBool(7), BoolInt(8)]), None);
    assert_eq!(c.check(&[IntInt(7), BoolInt(8)]), None);
}

#[test]
fn route_length_and_target_must_match_even_with_same_scalar_types() {
    let c = client(vec![Invoke(1, 7, Literal(Value::Num(0.into())))], 1);
    assert_eq!(c.check(&[]), None);
    assert_eq!(c.check(&[IntInt(8)]), None);
    assert_eq!(c.check(&[IntInt(7), IntInt(7)]), None);
    assert_eq!(c.check(&[IntBool(7)]), Some(Scalar::Bool));
}

#[test]
fn fixed_shape_does_not_excuse_invalid_operands_or_unused_bindings() {
    for expr in [
        Zero(Box::new(Literal(Value::Bit(true)))),
        Add(
            Box::new(Literal(Value::Num(0.into()))),
            Box::new(Literal(Value::Bit(true))),
        ),
        Bind(
            2,
            Box::new(Var(99)),
            Box::new(Literal(Value::Num(0.into()))),
        ),
    ] {
        assert_eq!(client(vec![Let(4, expr)], 3).check(&[]), None);
    }
    assert_eq!(client(vec![], 2).check(&[]), None);
    assert_eq!(client(vec![Unknown(3)], 3).check(&[]), None);
}

#[test]
fn later_arithmetic_constrains_an_ambiguous_earlier_call() {
    let exports = Exports {
        required: vec![],
        signatures: [(7, vec![])].into(),
        invariant: vec![],
    };
    let c = client(
        vec![Invoke(1, 7, Var(3)), Let(2, Zero(Box::new(Var(1))))],
        2,
    );
    let (route, result, _) = c.infer(&exports).unwrap();
    assert_eq!(route, [BoolInt(7)]);
    assert_eq!(result, Scalar::Bool);
}
