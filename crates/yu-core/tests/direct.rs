use num_bigint::BigInt;
use yu_core::interval::{
    Term::{Arr, Hole},
    exports::Exports,
};
use yu_core::mono::{
    Entry, Instr, LinkError, Operand, Outcome, Scalar, Value,
    assemble::{Draft, Part},
    client::Client,
    direct::CompileError,
    predict::{
        Expression::{Add, Bind, Literal, Var, Zero},
        Statement::{Invoke, Let},
    },
};

fn identity() -> Exports {
    let arrow = || Arr(Box::new(Hole(1)), Box::new(Hole(1)));
    Exports {
        required: vec![],
        signatures: [(17, vec![(Hole(0), arrow()), (arrow(), Hole(0))])].into(),
        invariant: vec![],
    }
}

#[test]
fn each_call_gets_the_original_depth_and_its_own_entry() {
    let n = BigInt::ONE << 200usize;
    let client = Client {
        captured: [(9, Value::Num(n.clone()))].into(),
        body: vec![
            Invoke(1, 17, Var(9)),
            Let(2, Add(Box::new(Var(1)), Box::new(Literal(Value::Num(-n))))),
            Invoke(1, 17, Zero(Box::new(Var(2)))),
        ],
        result: 1,
    };
    let draft = Draft::One(Part::Ready(Instr::Ret(Operand::Input)));
    let code = client
        .compile(&identity(), vec![(17, draft)], vec![])
        .unwrap();
    assert_eq!(code.output, Scalar::Bool);
    assert_eq!(
        code.image().entries,
        [Entry::IntInt(17), Entry::BoolBool(17)]
    );
    let exec = code.link().unwrap();
    assert_eq!(exec.run(0), Outcome::Timeout);
    // Reusing the executable starts with the original captures and
    // first entry after either a timeout or a completed execution.
    for depth in [1, 2, 1] {
        assert_eq!(exec.run(depth), Outcome::Ok(Value::Bit(true)));
    }
}

#[test]
fn a_local_block_preserves_hidden_captures_without_spending_call_depth() {
    let client = Client {
        captured: [(3, Value::Bit(true))].into(),
        body: vec![Let(
            1,
            Bind(3, Box::new(Literal(Value::Num(2.into()))), Box::new(Var(3))),
        )],
        result: 3,
    };
    let exec = client
        .compile(&identity(), vec![], vec![])
        .unwrap()
        .link()
        .unwrap();
    assert_eq!(exec.run(0), Outcome::Ok(Value::Bit(true)));
}

#[test]
fn distinguish_unsatisfiable_types_from_missing_code() {
    let client = |i| Client {
        captured: Default::default(),
        body: vec![Invoke(1, i, Literal(Value::Bit(true)))],
        result: 1,
    };
    assert_eq!(
        client(42).compile(&identity(), vec![], vec![]).unwrap_err(),
        CompileError::NoSolution
    );
    let code = client(17).compile(&identity(), vec![], vec![]).unwrap();
    assert_eq!(
        code.link().unwrap_err(),
        LinkError::MissingEntry {
            entry: 0,
            target: 17
        }
    );
}
