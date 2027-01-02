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
    #[cfg(all(feature = "syntax", feature = "pdf", not(target_family = "wasm")))]
    {
        let mut bytes = vec![];
        p.image().save_print(&mut bytes).unwrap();
        let loaded = Program::from_print_image(&bytes, 0, &mut [], |_| unreachable!()).unwrap();
        for depth in 0..=15 {
            assert_eq!(loaded.run(1, Value::Num(12.into()), depth), run(depth));
        }
    }
    assert_eq!(run(13), Some(Exit::Return(Outcome::Timeout)));
    assert_eq!(
        run(14),
        Some(Exit::Return(Outcome::Value(Value::Num(0.into()))))
    );
}

#[cfg(feature = "syntax")]
fn scalar_body(code: Vec<I>) -> super::super::image::Body {
    use super::super::{
        Base, Union,
        image::{Body, Entry},
    };
    Body {
        code,
        entries: std::array::from_fn(|i| {
            (i == Base::Bool as usize).then(|| Entry {
                returns: Union::ALL,
                nominal: None,
                calls: vec![],
            })
        })
        .into(),
    }
}

#[cfg(feature = "syntax")]
#[test]
fn direct_cells_agree_with_the_stack_machine() {
    use super::super::{
        Base,
        format::{Format, Kind},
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
        vec![
            I::Push(Value::Text("(".into())),
            I::Capture(3),
            I::Op(Op::Append),
            I::Push(Value::Text(", ".into())),
            capture(),
            I::Display,
            I::Op(Op::Append),
            I::Op(Op::Append),
            I::Push(Value::Text(", ".into())),
            I::Push(Value::float(-0.0)),
            I::Display,
            I::Op(Op::Append),
            I::Push(Value::Text(")".into())),
            I::Op(Op::Append),
            I::Op(Op::Append),
            I::Return,
        ],
        vec![
            I::Capture(2),
            I::Display,
            I::Capture(3),
            I::Display,
            I::Op(Op::Append),
            I::Push(Value::float(0.1)),
            I::Display,
            I::Op(Op::Append),
            I::Return,
        ],
        vec![
            I::Push(Value::Num(i64::MIN.into())),
            I::Display,
            I::Push(Value::Num(i64::MAX.into())),
            I::Display,
            I::Op(Op::Append),
            I::Push(Value::Num(num_bigint::BigInt::from(1) << 127)),
            I::Display,
            I::Op(Op::Append),
            I::Return,
        ],
    ];
    for code in cases {
        let body = scalar_body(code);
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
                let got = machine.direct(body.view(), bias).unwrap();
                let plain = machine
                    .eval_at(&exe, body.view(), Value::Bit(false), 1, bias)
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
fn direct_range_end_keeps_exact_bounds_and_requires_unit_subtraction() {
    use num_bigint::BigInt;
    let test = |n: i32| {
        scalar_body(vec![
            I::Capture(1),
            I::Capture(2),
            I::Push(Value::Num(n.into())),
            I::Op(Op::Sub),
            I::Op(Op::Greater),
            I::Return,
        ])
    };
    let (unit, other) = (test(1), test(2));
    let big = BigInt::from(1) << 257usize;
    for end in [-&big, i64::MIN.into(), 0.into(), i64::MAX.into(), big] {
        for delta in -1i32..=1 {
            let i = &end + delta;
            let expected = i > &end - 1i32;
            let mut machine = Machine::default();
            machine.stack.push(Slot::scalar(Value::Num(i)));
            machine.stack.push(Slot::scalar(Value::Num(end.clone())));
            assert_eq!(
                machine.direct(unit.view(), -1),
                Some(Exit::Return(Value::Bit(expected)))
            );
            assert!(machine.direct(other.view(), -1).is_none());
            machine.stack[0] = Slot::scalar(Value::float(0.0));
            assert!(machine.direct(unit.view(), -1).is_none());
        }
    }
}

#[cfg(feature = "syntax")]
#[test]
fn direct_text_reuses_bounded_scratch_without_changing_earlier_results() {
    let join = scalar_body(vec![
        I::Push(Value::Text("猫:".into())),
        I::Capture(0),
        I::Display,
        I::Op(Op::Append),
        I::Return,
    ]);
    let append = scalar_body(vec![
        I::Capture(0),
        I::Push(Value::Text("\n".into())),
        I::Op(Op::Append),
        I::Return,
    ]);
    let mut machine = Machine::default();
    machine.stack.push(Slot::scalar(Value::float(-0.0)));
    let Some(Exit::Return(first)) = machine.direct(join.view(), 0) else {
        panic!("expected a direct display")
    };
    let buffer = machine.text_scratch.as_ptr();
    machine.stack[0] = Slot::scalar(first.clone());
    let second = machine.direct(append.view(), 0);
    assert_eq!(machine.text_scratch.as_ptr(), buffer);

    let large = "犬".repeat(6000);
    machine.stack[0] = Slot::scalar(Value::Text(large.as_str().into()));
    for (body, expected) in [
        (&join, format!("猫:{large}")),
        (&append, format!("{large}\n")),
    ] {
        assert_eq!(
            machine.direct(body.view(), 0),
            Some(Exit::Return(Value::Text(expected.into())))
        );
        assert!(machine.text_scratch.capacity() <= 16 * 1024);
    }
    assert_eq!(first, Value::Text("猫:-0.0".into()));
    assert_eq!(second, Some(Exit::Return(Value::Text("猫:-0.0\n".into()))));
}

#[cfg(feature = "syntax")]
#[test]
fn direct_join_rejects_tags_and_non_display_expressions_before_writing() {
    let mut machine = Machine::default();
    let tag = Key { owner: 3, tag: 1 };
    machine.stack.push(Slot::Atom(Atom {
        tag: Some(LiveTag::new(tag)),
        value: Value::Text("tagged".into()),
    }));
    let text = || I::Push(Value::Text("prefix".into()));
    for mut code in [
        vec![text(), I::Capture(0), I::Display],
        vec![
            text(),
            I::Push(Value::Bit(false)),
            I::Op(Op::Append),
            text(),
        ],
        vec![text(), text(), I::Format(Box::default())],
        vec![text(), I::Stop, text()],
        vec![text(), I::Invoke(0), text()],
        vec![text(), I::Jump(2), text()],
        vec![text(), I::Op(Op::Append), text(), text()],
        vec![text(), text(), text()],
    ] {
        code.extend([I::Op(Op::Append), I::Return]);
        assert!(machine.direct(scalar_body(code).view(), 0).is_none());
        assert_eq!(machine.stack.len(), 1);
        assert_eq!(
            machine.stack[0]
                .atom()
                .unwrap()
                .tag
                .as_ref()
                .map(LiveTag::key),
            Some(tag)
        );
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
        Op::Eq,
        Op::Less,
        Op::Greater,
        Op::TextEq,
        Op::TextLess,
        Op::TextGreater,
        Op::Append,
        Op::Rational(Arithmetic::Add),
        Op::Rational(Arithmetic::Sub),
        Op::Rational(Arithmetic::Mul),
        Op::Rational(Arithmetic::Eq),
        Op::Rational(Arithmetic::Less),
        Op::Rational(Arithmetic::Greater),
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
            tag: Some(LiveTag::new(tag)),
            value: Value::Num((-9).into()),
        }),
        Slot::scalar(Value::Bit(false)),
        Slot::scalar(Value::Bit(true)),
        Slot::scalar(Value::float(-0.0)),
        Slot::scalar(Value::float(0.0)),
        Slot::scalar(Value::Float(0x7ff8_0000_0000_0042)),
        Slot::scalar(Value::Text("別の文".into())),
        Slot::Atom(Atom {
            tag: Some(LiveTag::new(tag)),
            value: Value::Text("原稿".into()),
        }),
        Slot::scalar(Value::Text("原稿".into())),
        Slot::scalar(Value::Text("原稿".into())),
        Slot::scalar(Value::Rat(
            super::super::Rational::new(5.into(), 7.into()).unwrap(),
        )),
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
                        if let (Value::Text(x), Value::Text(y)) = (&a.value, &b.value) {
                            assert!(std::sync::Arc::ptr_eq(x, y));
                        }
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
fn transfers_restore_wide_integers_after_repeated_counter_writes() {
    use num_bigint::BigInt;
    let big = BigInt::from(1) << 513usize;
    let original = [Value::Num(-&big), Value::Num(big), Value::Bit(true)];
    let mut cells = original.clone().map(Slot::scalar);
    let mut choices = choices::Choices::default();
    choices.offer(0..2, 0, 2, true, 4, Default::default());
    choices.transfer(&mut cells, 0, 0).unwrap();
    choices.transfer(&mut cells, 0, 1).unwrap();
    assert_eq!(cells[1].atom().unwrap().value, original[0]);
    *choices.destination(&mut cells, 1).unwrap() = Slot::scalar(Value::Num(7.into()));
    choices.transfer(&mut cells, 1, 0).unwrap();
    assert_eq!(cells[0].atom().unwrap().value, Value::Num(7.into()));
    assert!(choices.resolve(2, true, &mut cells).is_none());
    assert_eq!(cells.map(|x| x.take().unwrap().value), original);
}

#[cfg(feature = "syntax")]
#[test]
fn integer_transfers_keep_the_first_snapshot_across_zero_and_wide_values() {
    use num_bigint::BigInt;
    let wide = (BigInt::from(1) << 521usize) + 7u32;
    let number = |n: BigInt| Slot::scalar(Value::Num(n));
    let mut cells = [
        number(0.into()),
        number(0.into()),
        Slot::scalar(Value::Bit(false)),
    ];
    let mut choices = choices::Choices::default();
    choices.offer(0..2, 1, 2, true, 4, Default::default());
    // Even a zero-to-zero transfer must save the old destination.
    choices.transfer(&mut cells, 0, 1).unwrap();
    cells[1] = number(wide.clone());
    for n in [
        -&wide,
        0.into(),
        0.into(),
        1.into(),
        (-1).into(),
        u64::MAX.into(),
        7.into(),
        wide.clone(),
        wide,
        7.into(),
    ] {
        cells[0] = number(n.clone());
        choices.transfer(&mut cells, 0, 1).unwrap();
        let result = cells[1].atom().unwrap();
        assert_eq!(result.tag, None);
        assert_eq!(result.value, Value::Num(n));
    }
    assert!(choices.resolve(2, true, &mut cells).is_none());
    assert_eq!(cells[1].atom().unwrap().value, Value::Num(0.into()));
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

#[cfg(all(feature = "syntax", feature = "pdf", not(target_family = "wasm")))]
#[test]
fn print_steps_use_declared_masks_even_for_constant_initializers() {
    use super::super::Image;
    // scalar_body declares ALL. Although the literal is false, a guard
    // needs a slot whose entire declared mask can be read as a bit.
    let body = || scalar_body(vec![I::Push(Value::Bit(false)), I::Return]);
    let image = Image {
        layouts: Default::default(),
        initializers: 1,
        bodies: vec![body(), body()].into(),
    };
    let mut bytes = Vec::new();
    image.save_print(&mut bytes).unwrap();
    let load = |step| Program::from_print_image(&bytes, 1, &mut [step], |_| handlers::Kind::Scalar);
    assert!(load(Step::Eval(0)).is_some());
    assert!(load(Step::Unless { test: 0, target: 1 }).is_none());
}

#[cfg(feature = "syntax")]
#[test]
fn prelink_validation_checks_even_unexecuted_transfers() {
    use super::super::Binding;
    let pending = Program::prepare_module(
        vec![Function {
            bindings: vec![
                Expr::Literal(Value::Bit(false)),
                Expr::Literal(Value::Num(7.into())),
            ],
            body: Expr::Literal(Value::Bit(false)),
        }],
        &[Binding::Value(0), Binding::Value(1)],
        Default::default(),
        None,
    )
    .unwrap();
    let solved = pending.inspect(&[]).expect("initializers already ordered");
    let scalar = |_| handlers::Kind::Scalar;
    let valid = [
        Step::Eval(0),
        Step::Unless { test: 0, target: 3 },
        Step::Eval(1),
    ];
    let invalid = [
        Step::Eval(0),
        Step::Unless { test: 0, target: 3 },
        Step::Set { from: 0, to: 1 },
    ];
    assert!(solved.check_steps(&mut valid.clone(), scalar));
    assert!(!solved.check_steps(&mut invalid.clone(), scalar));
    let masks = (0..3).map(solved.solved_types()).collect::<Vec<_>>();
    let image = pending.link().unwrap();
    assert_eq!(masks, (0..3).map(image.solved_types()).collect::<Vec<_>>());
    assert!(image.check_steps(&mut valid.clone(), scalar));
    assert!(!image.check_steps(&mut invalid.clone(), scalar));
    #[cfg(all(feature = "pdf", not(target_family = "wasm")))]
    {
        let mut bytes = Vec::new();
        image.image().save_print(&mut bytes).unwrap();
        let load = |steps: &mut [Step]| Program::from_print_image(&bytes, 2, steps, scalar);
        assert!(load(&mut valid.clone()).is_some());
        assert!(load(&mut invalid.clone()).is_none());
        assert!(load(&mut [Step::Eval(usize::MAX)]).is_none());
        assert!(load(&mut [Step::Unless { test: 1, target: 1 }]).is_none());
    }
}

#[cfg(feature = "syntax")]
#[test]
fn prelink_validation_follows_transitive_slot_and_range_reads() {
    use super::super::{Binding, ListSpan};
    let bit = || Expr::Literal(Value::Bit(false));
    let number = || Expr::Literal(Value::Num(7.into()));
    let plain = |body| Function {
        bindings: Vec::new(),
        body,
    };
    for indirect in [false, true] {
        for early in [false, true] {
            let index = usize::from(early);
            let (binding, reader) = if indirect {
                (
                    Binding::List(
                        ListSpan {
                            start: index + 1,
                            count: 1,
                        },
                        None,
                    ),
                    Expr::CapturedIndex(0, Box::new(Expr::Literal(Value::Num(0.into())))),
                )
            } else {
                (Binding::Value(index), Expr::Capture(0))
            };
            let mut bindings = vec![number(), Expr::Call(1, Box::new(bit()))];
            if early {
                bindings.swap(0, 1);
            }
            let entry = Function {
                bindings,
                body: bit(),
            };
            let pending = Program::prepare_module(
                vec![
                    entry,
                    plain(Expr::Call(2, Box::new(Expr::Read(0)))),
                    plain(reader),
                ],
                &[binding],
                Default::default(),
                None,
            )
            .unwrap();
            assert_eq!(pending.inspect(&[]).is_none(), early);
            let linked = pending.link();
            assert_eq!(linked.is_err(), early);
            #[cfg(all(feature = "pdf", not(target_family = "wasm")))]
            if let Ok(program) = linked {
                // A private call requires the general linker. Its control
                // tape must still be validated against the actual entries.
                let mut bytes = Vec::new();
                program.image().save_print(&mut bytes).unwrap();
                let load = |step| {
                    Program::from_print_image(&bytes, 2, &mut [step], |_| handlers::Kind::Scalar)
                };
                assert!(load(Step::Eval(1)).is_some());
                assert!(load(Step::Unless { test: 1, target: 1 }).is_none());
            }
        }
    }
}

#[cfg(feature = "syntax")]
#[test]
fn script_capture_positions_match_explicit_slots_and_bounds() {
    use super::super::{Binding, Error};
    for len in [0, 1, 3] {
        let slots = (0..len).map(Binding::Value).collect::<Vec<_>>();
        for pos in (0..=len).chain([usize::MAX]) {
            let functions = vec![
                Function {
                    bindings: (0..len)
                        .map(|i| Expr::Literal(Value::Bit(i == 0)))
                        .collect(),
                    body: Expr::Literal(Value::Bit(false)),
                },
                Function {
                    bindings: vec![],
                    body: Expr::Capture(pos),
                },
            ];
            let explicit =
                Program::prepare_module(functions.clone(), &slots, Default::default(), None);
            let script = Program::prepare_script(functions, Default::default(), None);
            if pos < len {
                let expected = explicit.unwrap().link().unwrap();
                let actual = script.unwrap().link().unwrap();
                assert_eq!(actual.signature(1), expected.signature(1));
                assert!(actual.signature(1).is_some());
            } else {
                let error = script.err().unwrap();
                assert_eq!(error.error, Error::Unbound(pos));
                assert_eq!(Some(error), explicit.err());
            }
        }
    }
}

#[test]
fn live_tags_preserve_owners_and_boundary_indices() {
    let last = u32::MAX as usize;
    for owner in [0, 1, last, last.saturating_add(1), usize::MAX] {
        for tag in [0, 1, last, last.saturating_add(1), usize::MAX] {
            let key = Key { owner, tag };
            let stored = LiveTag::new(key);
            assert_eq!(stored.key(), key);
            assert_eq!(stored.clone().key(), key);
            assert_eq!(
                matches!(stored, LiveTag::Inline { .. }),
                owner <= last && tag <= last
            );
        }
    }
    #[cfg(target_pointer_width = "64")]
    assert!(size_of::<Atom>() < size_of::<(Option<Key>, Value)>());
    eprintln!("Slot {} B, Atom {} B", size_of::<Slot>(), size_of::<Atom>());
}
