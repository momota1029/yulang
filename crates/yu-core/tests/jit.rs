#![cfg(feature = "jit")]

use num_bigint::BigInt;
use yu_core::interval::Term;
use yu_core::mono::{Code::*, Entry::*, Instr::*, Operand::*, Outcome, Program, Value};
use yu_core::recursive::{Action, Arg, Body, Definition, Definitions, Parameter};

#[test]
fn one_generalized_body_serves_two_types_but_a_capture_is_shared() {
    let mut ds = Definitions {
        names: vec![7],
        captured: vec![],
        declarations: [(
            7,
            Definition {
                param: Parameter::Plain(Term::Hole(8)),
                body: Body::One(Action::Ret(Arg::Input)),
                extra: vec![],
            },
        )]
        .into(),
    };
    let entries = vec![IntInt(7), BoolBool(7), IntInt(7)];
    let batch = ds.resolve().unwrap().export(entries.clone()).unwrap();
    assert_eq!(batch.image.code.len(), 1);
    let p = batch.image.link().unwrap();
    let jit = p.jit().unwrap();
    for (i, v) in [
        (0, Value::Num((-12).into())),
        (1, Value::Bit(false)),
        (2, Value::Num(0.into())),
    ] {
        assert_eq!(jit.run(i, v.clone(), 1), Outcome::Ok(v));
    }
    assert_eq!(jit.run(0, Value::Bit(true), 1), Outcome::Stuck);
    assert_eq!(jit.run(3, Value::Bit(false), 1), Outcome::Stuck);
    ds.captured = vec![8];
    let group = ds.resolve().unwrap();
    assert!(group.solve(&entries[..1]).is_some());
    assert!(group.solve(&entries[1..2]).is_some());
    assert!(group.export(entries).is_err());
}

#[test]
fn overflow_after_a_chain_retries_the_entire_pure_call() {
    let wide = BigInt::from(1u8) << 143usize;
    let p = Program::link(
        vec![
            (9, One(Chain(3, 5, Input))),
            (3, One(Ret(Pred))),
            (5, IfZero(Ret(Const(wide.clone())), Ret(Pred))),
            (7, One(Ret(Const((-1).into())))),
        ],
        vec![IntInt(9), IntBool(7)],
    )
    .unwrap();
    let jit = p.jit().unwrap();
    for x in [
        BigInt::from(i64::MIN),
        BigInt::from(i64::MIN + 1),
        wide.clone(),
        -wide.clone(),
        0.into(),
        1.into(),
        2.into(),
    ] {
        for depth in 0..5 {
            let v = Value::Num(x.clone());
            assert_eq!(jit.run(0, v.clone(), depth), p.run(0, v, depth));
        }
    }
    assert_eq!(jit.run(1, Value::Num(1.into()), 1), Outcome::Stuck);
}

#[test]
fn deep_tail_calls_use_native_branches_and_chain_legs_reuse_depth() {
    let p = Program::link(
        vec![
            (30, IfZero(Ret(Const(4.into())), Call(30, Pred))),
            (6, One(Chain(30, 30, Input))),
        ],
        vec![IntInt(6)],
    )
    .unwrap();
    let jit = p.jit().unwrap();
    assert_eq!(
        jit.run(0, Value::Num(100000.into()), 100001),
        Outcome::Timeout
    );
    assert_eq!(
        jit.run(0, Value::Num(100000.into()), 100002),
        Outcome::Ok(Value::Num(4.into()))
    );
}

#[test]
fn empty_module_has_no_callable_entry() {
    let p = Program::link(vec![], vec![]).unwrap();
    assert_eq!(p.jit().unwrap().run(0, Value::Bit(true), 1), Outcome::Stuck);
}
