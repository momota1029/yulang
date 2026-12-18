use super::super::{Expr, Function, Op};
use super::*;

fn countdown() -> Function {
    let zero = || Expr::Literal(Value::Num(0.into()));
    let cmp = || Expr::Binary(Op::Greater, Box::new(Expr::Read(0)), Box::new(zero()));
    let pred = Expr::Binary(
        Op::Sub,
        Box::new(Expr::Read(0)),
        Box::new(Expr::Literal(Value::Num(1.into()))),
    );
    let call = Expr::Call(0, Box::new(pred));
    // The call returns through two unconditional jumps.
    let inner = Expr::Branch(Box::new(cmp()), Box::new(call), Box::new(zero()));
    Function {
        bindings: vec![],
        body: Expr::Branch(Box::new(cmp()), Box::new(inner), Box::new(zero())),
    }
}

#[test]
fn tail_chain_retains_only_the_argument_and_existing_prefix() {
    let program = Program::compile(vec![countdown()]).unwrap();
    let exe = program.into_image().link().unwrap();
    let mut machine = Machine::default();
    machine.stack.push(Slot::scalar(Value::Bit(true)));
    let mut space = None;
    for n in [2, 100_000] {
        let input = Value::Num(n.into());
        let Exit::Return(Some(slot)) = machine.eval(&exe, 0, input, n + 1).unwrap() else {
            panic!("countdown failed")
        };
        assert_eq!(slot.take().unwrap().value, Value::Num(0.into()));
        assert_eq!(machine.stack.len(), 1);
        assert_eq!(machine.stack[0].atom().unwrap().value, Value::Bit(true));
        assert_eq!(machine.frames.capacity(), 0);
        assert_eq!(
            *space.get_or_insert(machine.stack.capacity()),
            machine.stack.capacity()
        );
    }
}

#[test]
fn siblings_recover_the_callers_logical_depth_after_a_tail_chain() {
    let child = Expr::Call(0, Box::new(Expr::Read(0)));
    let add = Function {
        bindings: vec![],
        body: Expr::Binary(Op::Add, Box::new(child.clone()), Box::new(child)),
    };
    let p = Program::compile(vec![countdown(), add]).unwrap();
    let run = |depth| p.run(1, Value::Num(12.into()), depth);
    assert_eq!(run(13), Some(Exit::Return(Outcome::Timeout)));
    assert_eq!(
        run(14),
        Some(Exit::Return(Outcome::Value(Value::Num(0.into()))))
    );
}

#[cfg(feature = "syntax")]
#[test]
fn direct_cells_agree_with_the_stack_machine() {
    use super::super::{
        Base, Union,
        format::{Format, Kind},
        image::{Body, Entry},
    };
    let exe = Program::compile(vec![countdown()])
        .unwrap()
        .into_image()
        .link()
        .unwrap();
    let capture = || I::Capture(1);
    let cases = [
        vec![I::Push(Value::Bit(true)), I::Return],
        vec![capture(), I::Return],
        vec![capture(), I::Display, I::Return],
        vec![I::Capture(2), I::Display, I::Return],
        vec![I::Capture(3), I::Display, I::Return],
        vec![I::Push(Value::float(-0.0)), I::Display, I::Return],
        vec![
            I::Push(Value::Num(num_bigint::BigInt::from(1) << 127)),
            I::Display,
            I::Return,
        ],
        vec![capture(), I::Cast(Base::Rat), I::Return],
        vec![capture(), I::Cast(Base::Float), I::Return],
        vec![
            capture(),
            I::Format(Box::new(Format {
                kind: Kind::Lower,
                alternate: true,
                width: 6,
                zero: true,
                ..Default::default()
            })),
            I::Return,
        ],
        vec![
            I::Capture(3),
            I::Format(Box::new(Format {
                kind: Kind::Debug,
                fill: Some('蝶'),
                width: 6,
                ..Default::default()
            })),
            I::Return,
        ],
        vec![
            I::Capture(2),
            I::JumpUnless(4),
            capture(),
            I::Jump(5),
            I::Push(Value::Num(7.into())),
            I::Return,
        ],
        vec![
            capture(),
            I::Push(Value::Num(3.into())),
            I::Op(Op::Add),
            I::Return,
        ],
        vec![
            capture(),
            I::Push(Value::Num(3.into())),
            I::Op(Op::Greater),
            I::Return,
        ],
        vec![
            capture(),
            I::Push(Value::Num(0.into())),
            I::Op(Op::Div),
            I::Return,
        ],
        vec![
            I::Capture(3),
            I::Push(Value::Text("後".into())),
            I::Op(Op::Append),
            I::Return,
        ],
    ];
    for code in cases {
        let body = Body {
            code,
            entries: std::array::from_fn(|i| {
                (i == Base::Bool as usize).then(|| Entry {
                    returns: Union::ALL,
                    nominal: None,
                    calls: vec![],
                })
            })
            .into(),
        };
        for bit in [true, false] {
            for bias in [-1, 0, 1] {
                let mut machine = Machine::default();
                machine
                    .stack
                    .resize((1 + bias) as usize, Slot::scalar(Value::Bit(false)));
                machine.stack.extend(
                    [
                        Value::Num(4.into()),
                        Value::Bit(bit),
                        Value::Text("前".into()),
                    ]
                    .map(Slot::scalar),
                );
                let n = machine.stack.len();
                let got = machine.direct(&body, bias).unwrap();
                let plain = machine
                    .eval_at(&exe, &body, Value::Bit(false), 1, bias)
                    .unwrap();
                // eval_at restores the temporary stack on successful
                // return. Abort terminates the VM with no live caller.
                let completed = matches!(plain, Exit::Return(_));
                assert_eq!(got, plain.map(|s| s.unwrap().take().unwrap().value));
                if completed {
                    assert_eq!(machine.stack.len(), n);
                }
                assert!(machine.frames.is_empty());
            }
        }
    }
}

#[cfg(feature = "syntax")]
#[test]
fn direct_numbers_match_the_owned_operators_including_aliases_and_failures() {
    use super::super::{Arithmetic, Rational};
    use num_bigint::BigInt;
    let huge = BigInt::from(1) << 1200usize;
    let values = [
        Value::Num(0.into()),
        Value::Num(1.into()),
        Value::Num((-17).into()),
        Value::Num(-&huge),
        Value::Num(huge.clone()),
        Value::Num(&huge + 1),
        Value::Rat(Rational::new(1.into(), 3.into()).unwrap()),
        Value::float(-0.0),
        Value::float(f64::INFINITY),
        Value::float(f64::NAN),
        Value::Bit(false),
        Value::Text("12".into()),
    ];
    for op in [
        Op::Add,
        Op::Sub,
        Op::Mul,
        Op::Div,
        Op::Real(Arithmetic::Add),
        Op::Real(Arithmetic::Sub),
        Op::Real(Arithmetic::Mul),
        Op::Real(Arithmetic::Div),
        Op::Real(Arithmetic::Less),
        Op::Real(Arithmetic::Greater),
        Op::Real(Arithmetic::Eq),
        Op::Rational(Arithmetic::Div),
    ] {
        for x in &values {
            for y in &values {
                assert_eq!(
                    op.borrowed(x, y),
                    op.apply(x.clone(), y.clone()),
                    "{x:?} {op:?} {y:?}"
                );
            }
        }
    }
}

#[cfg(feature = "syntax")]
#[test]
fn transfers_preserve_tags_and_arbitrary_precision_values_across_slot_reuse() {
    use num_bigint::BigInt;
    let big = BigInt::from(1) << 513usize;
    let tag = Key { owner: 3, tag: 1 };
    let values = [
        Slot::scalar(Value::Num(big.clone())),
        Slot::scalar(Value::Num(-&big)),
        Slot::scalar(Value::Num(0.into())),
        Slot::scalar(Value::Num(7.into())),
        Slot::Atom(Atom {
            tag: Some(tag),
            value: Value::Num((-9).into()),
        }),
        Slot::scalar(Value::Text("原稿".into())),
        Slot::List(lists::List::one(Value::Num(big))),
    ];
    let mut choices = choices::Choices::default();
    for old in &values {
        for src in &values {
            let mut cells = [old.clone(), src.clone()];
            choices.transfer(&mut cells, 1, 0).unwrap();
            for value in &cells {
                match (value, src) {
                    (Slot::Atom(a), Slot::Atom(b)) => {
                        assert_eq!(a.tag, b.tag);
                        assert_eq!(a.value, b.value);
                    }
                    (Slot::List(a), Slot::List(b)) => assert_eq!(a.slice(), b.slice()),
                    _ => panic!("wrong slot variant"),
                }
            }
        }
    }
}

#[cfg(feature = "syntax")]
#[test]
fn switch_checks_the_index_type_the_table_and_the_selected_case() {
    use super::super::Binding;
    let program = Program::closed(
        vec![Function {
            bindings: vec![
                Expr::Literal(Value::Num(1.into())),
                Expr::Literal(Value::Bit(true)),
            ],
            body: Expr::Literal(Value::Bit(false)),
        }],
        &[Binding::Value(0), Binding::Value(1)],
        Default::default(),
        None,
    )
    .unwrap();
    let steps = |index, entries: &[usize]| {
        [
            Step::Eval(0),
            Step::Switch {
                index,
                targets: entries.into(),
            },
            Step::Eval(1),
        ]
    };
    let check = |s: &mut [Step]| program.check_steps(s, |_| handlers::Kind::Scalar);
    assert!(!check(&mut steps(1, &[3])));
    assert!(!check(&mut steps(0, &[])));
    assert!(!check(&mut steps(0, &[4, 2])));
    let run = |mut code: [Step; 3]| {
        assert!(check(&mut code));
        let mut seen = Vec::new();
        let result = program.run_script(
            &code,
            32,
            None,
            None,
            |_, _| None,
            |i, _| {
                seen.push(i);
                Some(())
            },
        );
        (result, seen)
    };
    assert!(run(steps(0, &[2])).0.is_none());
    assert_eq!(run(steps(0, &[3, 2])).1, [Some(0), Some(1)]);
    assert_eq!(run(steps(0, &[2, 3])).1, [Some(0)]);
}
