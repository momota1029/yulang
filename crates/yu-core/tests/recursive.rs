use std::collections::HashMap;

use yu_core::interval::{
    Base::{Bool, Int},
    Term::{Atom, Field, Hole},
    View,
};
use yu_core::mono::{
    Entry::{BoolBool, IntInt},
    Outcome,
    Value::{Bit, Num},
    client::Client,
    predict::{Expression::Literal, Statement::Invoke},
};
use yu_core::recursive::{
    Action::{Call, Dot, Ret},
    Arg::{Dec, Input, Literal as Lit, Pack, Unpack},
    Body::{self, IfZero, One},
    Clause, Definition, Definitions, Error,
    Parameter::{self, Method, Plain},
    Stats,
};

fn group(defs: impl IntoIterator<Item = (u64, Parameter, Body)>) -> Definitions {
    let mut names = vec![];
    let mut declarations = HashMap::new();
    for (i, param, body) in defs {
        names.push(i);
        declarations.insert(
            i,
            Definition {
                param,
                body,
                extra: vec![],
            },
        );
    }
    Definitions {
        names,
        declarations,
        captured: vec![],
    }
}

fn mixed(f: u64) -> Client {
    Client {
        captured: HashMap::new(),
        body: vec![
            Invoke(4, f, Literal(Bit(true))),
            Invoke(5, f, Literal(Num(3.into()))),
        ],
        result: 5,
    }
}

#[test]
fn sparse_captures_remain_shared_across_distinct_instantiations() {
    let f = u64::MAX - 1;
    let x = u64::MAX;
    let mut g = group([(f, Plain(Hole(x)), One(Ret(Input)))]);
    let p = g.compile(mixed(f)).unwrap();
    assert_eq!(p.image().entries, [BoolBool(f), IntInt(f)]);
    assert_eq!(p.link().unwrap().run(1), Outcome::Ok(Num(3.into())));
    g.captured = vec![8, x, x];
    let r = g.resolve().unwrap();
    let s = r.solve(&[BoolBool(f)]).unwrap();
    assert!(matches!(s.get(x).view(), View::Atom(Bool)));
    assert!(matches!(s.get(1).view(), View::Any));
    assert!(r.solve(&[BoolBool(f), IntInt(f)]).is_none());
    assert!(matches!(r.compile(mixed(f)), Err(Error::Client(_))));
}

#[test]
fn required_bounds_of_unused_components_share_captures_only() {
    let mut g = group([
        (1, Plain(Hole(7)), One(Ret(Input))),
        (2, Plain(Hole(7)), One(Ret(Input))),
    ]);
    g.declarations.get_mut(&1).unwrap().extra = vec![
        Clause::Within(8, vec![Atom(Int)], vec![]),
        Clause::Same(7, 8),
    ];
    g.declarations.get_mut(&2).unwrap().extra = vec![Clause::Le(Hole(7), Atom(Bool))];
    assert!(g.resolve().is_ok());
    g.captured = vec![7];
    assert_eq!(g.resolve().unwrap_err(), Error::InconsistentCaptures);
}

#[test]
fn captured_inputs_can_widen_until_an_upper_bound_prevents_it() {
    let mut g = group([
        (
            0,
            Plain(Atom(Int)),
            IfZero(Call(1, Lit(Bit(false))), Call(1, Input)),
        ),
        (1, Plain(Hole(7)), One(Ret(Lit(Num(5.into()))))),
    ]);
    // Using the same captured parameter with both inputs is also legal:
    // Any is a common upper bound until the body constrains it further.
    assert!(g.resolve().unwrap().solve(&[IntInt(0)]).is_some());
    g.captured = vec![7];
    assert!(g.resolve().unwrap().solve(&[IntInt(0)]).is_some());
    g.declarations.get_mut(&1).unwrap().extra = vec![Clause::Le(Hole(7), Atom(Bool))];
    assert!(matches!(g.resolve(), Err(Error::InconsistentComponent(0))));
}

#[test]
fn external_calls_in_one_body_get_independent_private_slots() {
    let mut g = down();
    let caller = g.declarations.get_mut(&0).unwrap();
    caller.body = IfZero(
        Dot(1, "next".into(), 10, Lit(Bit(true))),
        Dot(1, "next".into(), 20, Input),
    );
    caller.extra = vec![
        Clause::Le(Hole(10), Field("box".into(), Box::new(Atom(Bool)))),
        Clause::Le(Hole(20), Field("box".into(), Box::new(Atom(Int)))),
    ];
    g.declarations.get_mut(&2).unwrap().body = One(Ret(Lit(Num(5.into()))));
    assert!(g.resolve().unwrap().solve(&[IntInt(0)]).is_some());
    g.captured = vec![7];
    assert_eq!(g.resolve().unwrap_err(), Error::InconsistentComponent(0));
}

fn down() -> Definitions {
    group([
        (
            0,
            Plain(Atom(Int)),
            IfZero(Ret(Lit(Num(42.into()))), Dot(1, "next".into(), 10, Dec)),
        ),
        (
            1,
            Plain(Hole(7)),
            One(Ret(Pack("box".into(), Box::new(Input)))),
        ),
        (
            2,
            Method("box".into(), "next".into(), Hole(9)),
            One(Call(0, Unpack("box".into(), 11))),
        ),
    ])
}

#[test]
fn method_edge_completes_a_recursive_component() {
    let g = down();
    let r = g.resolve().unwrap();
    assert_eq!(
        r.stats(),
        Stats {
            rounds: 1,
            graphs: 1,
            saved_components: 2
        }
    );
    assert_eq!(r.plan()[0].target, 2);
    let client = Client {
        captured: HashMap::new(),
        body: vec![Invoke(4, 0, Literal(Num(2.into())))],
        result: 4,
    };
    let p = r.compile(client).unwrap().link().unwrap();
    assert_eq!(p.run(4), Outcome::Timeout);
    assert_eq!(p.run(5), Outcome::Ok(Num(42.into())));
}

#[test]
fn distinct_receivers_and_repeated_names_share_one_closure() {
    let mut g = down();
    g.declarations.get_mut(&0).unwrap().body = IfZero(
        Dot(1, "next".into(), 10, Input),
        Dot(1, "next".into(), 20, Dec),
    );
    g.names.extend([0, 2]);
    let r = g.resolve().unwrap();
    assert_eq!(
        r.stats(),
        Stats {
            rounds: 1,
            graphs: 1,
            saved_components: 2
        }
    );
    assert_eq!(
        r.plan().iter().map(|p| p.dot.slot).collect::<Vec<_>>(),
        [10, 20, 10, 20]
    );
}

#[test]
fn method_for_the_producer_unlocks_the_outer_receiver_next_round() {
    let mut g = down();
    g.declarations.get_mut(&1).unwrap().body = One(Dot(3, "wrap".into(), 14, Input));
    let more = group([
        (
            3,
            Plain(Hole(12)),
            One(Ret(Pack("inner".into(), Box::new(Input)))),
        ),
        (
            4,
            Method("inner".into(), "wrap".into(), Hole(13)),
            One(Ret(Pack(
                "box".into(),
                Box::new(Unpack("inner".into(), 15)),
            ))),
        ),
    ]);
    g.names.extend(more.names);
    g.declarations.extend(more.declarations);
    let r = g.resolve().unwrap();
    assert_eq!(
        r.stats(),
        Stats {
            rounds: 2,
            graphs: 3,
            saved_components: 4
        }
    );
    assert_eq!(
        r.plan().iter().map(|p| p.target).collect::<Vec<_>>(),
        [4, 2]
    );
}

#[test]
fn an_upper_bound_alone_cannot_select_a_method() {
    let mut g = down();
    g.declarations.get_mut(&1).unwrap().body = One(Call(1, Input));
    g.declarations.get_mut(&0).unwrap().extra = vec![Clause::Le(
        Hole(10),
        Field("box".into(), Box::new(Atom(Int))),
    )];
    assert!(matches!(
        g.resolve(),
        Err(Error::Unresolved {
            caller: 0,
            producer: 1,
            slot: 10,
            ..
        })
    ));
}

#[test]
fn a_boolean_consumer_constrains_an_earlier_recursive_call() {
    use yu_core::mono::Entry::IntBool;
    use yu_core::mono::predict::{
        Expression::{Var, Zero},
        Statement::Let,
    };
    let g = group([
        (17, Plain(Hole(7)), One(Call(17, Input))),
        (18, Plain(Atom(Bool)), One(Ret(Input))),
    ]);
    let mut client = Client {
        captured: HashMap::new(),
        body: vec![Invoke(4, 17, Literal(Num(1.into()))), Invoke(6, 18, Var(4))],
        result: 6,
    };
    let p = g.compile(client.clone()).unwrap();
    assert_eq!(p.image().entries, [IntBool(17), BoolBool(18)]);
    assert!(matches!(p.witness.get(7).view(), View::Any));
    assert_eq!(p.link().unwrap().run(5), Outcome::Timeout);
    client.body.insert(1, Let(5, Zero(Box::new(Var(4)))));
    assert!(matches!(g.compile(client), Err(Error::Client(_))));
}

#[test]
fn joint_rejection_can_still_leave_a_later_solution() {
    use yu_core::mono::{Entry::IntBool, predict::Expression::Var};
    let mut g = group([
        (17, Plain(Hole(7)), One(Call(17, Input))),
        (18, Plain(Atom(Bool)), One(Ret(Input))),
    ]);
    let client = Client {
        captured: HashMap::new(),
        body: vec![
            Invoke(1, 17, Literal(Num(0.into()))),
            Invoke(2, 17, Literal(Num(1.into()))),
            Invoke(3, 18, Var(2)),
        ],
        result: 1,
    };
    let first = g.compile(client.clone()).unwrap();
    assert_eq!(
        first.image().entries,
        [IntInt(17), IntBool(17), BoolBool(18)]
    );
    // Sharing function 17's result rules out giving it two different
    // scalar types. Both occurrences can agree on Bool.
    g.captured = vec![17];
    let second = g.compile(client).unwrap();
    assert_eq!(
        second.image().entries,
        [IntBool(17), IntBool(17), BoolBool(18)]
    );
    assert!(matches!(second.witness.get(17).view(), View::Atom(Bool)));
}

#[test]
fn dangling_calls_and_missing_declarations_are_rejected_before_solving() {
    let mut g = down();
    g.names.retain(|&i| i != 1);
    assert_eq!(
        g.resolve().unwrap_err(),
        Error::MissingTarget {
            caller: 0,
            target: 1
        }
    );
    g.names.push(1);
    g.declarations.remove(&1);
    assert_eq!(g.resolve().unwrap_err(), Error::MissingDefinition(1));
}
