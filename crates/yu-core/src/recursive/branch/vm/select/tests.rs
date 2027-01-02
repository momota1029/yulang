use super::*;
use crate::recursive::branch::{Binding, Expr, Function};

// Prepare the same steps over per-body vectors and the shared print buffer.
pub(super) fn each_storage(code: Program, check: impl Fn(Program)) {
    #[cfg(all(feature = "pdf", not(target_family = "wasm")))]
    {
        let mut bytes = Vec::new();
        code.image().save_print(&mut bytes).unwrap();
        check(
            Program::from_print_image(
                &bytes,
                code.initializer_count(),
                &mut [],
                |_| unreachable!(),
            )
            .unwrap(),
        );
    }
    check(code);
}

fn program(bit: bool) -> Program {
    let num = |i: i64| Expr::Literal(Value::Num(i.into()));
    let mut bindings = vec![Expr::Literal(Value::Bit(bit)), num(12)];
    for i in 2..8 {
        bindings.push(Expr::Branch(
            Box::new(Expr::Read(1)),
            Box::new(Expr::Read(i)),
            Box::new(num(-(i as i64))),
        ));
    }
    let slots = (0..bindings.len()).map(Binding::Value).collect::<Vec<_>>();
    Program::module(
        vec![Function {
            bindings,
            body: num(0),
        }],
        &slots,
    )
    .unwrap()
}

#[test]
fn private_copies_keep_live_reads_publications_and_interior_entries() {
    for b in [false, true] {
        let code = program(b);
        for enter_middle in [false, true] {
            let mut steps = (0..8).map(Step::Eval).collect::<Vec<_>>();
            if enter_middle {
                steps.insert(2, Step::Jump(4));
            }
            let mut grouped = steps.clone();
            code.group_selections(&mut grouped, |i| i != 6);
            let first = 2 + usize::from(enter_middle);
            assert!(matches!(grouped[first], Step::Select(_)));
            assert!(matches!(grouped[first + 1], Step::Eval(3)));
            let run = |ops: &[Step], depth| {
                let mut events = vec![];
                let end = code.run_script(
                    ops,
                    depth,
                    None,
                    None,
                    |_, _| None,
                    |i, v| {
                        if i? >= 6 {
                            events.push((i, v.clone()));
                        }
                        Some(())
                    },
                );
                (end, events)
            };
            for depth in [0, 1, 17] {
                assert_eq!(run(&steps, depth), run(&grouped, depth));
            }
            assert_eq!(run(&grouped, 1).1.len(), 2);
        }
    }
}

#[test]
fn list_fields_skip_the_dead_arm_and_keep_casts_separate() {
    let code = program(true);
    let mut steps = (3..8)
        .map(|to| {
            Step::List(Box::new(lists::Instruction {
                to,
                cast: (to == 7).then_some(Base::Rat),
                op: lists::Op::Select {
                    test: 0,
                    yes: 1,
                    no: 2,
                },
            }))
        })
        .collect::<Vec<_>>();
    code.group_selections(&mut steps, |_| false);
    let Step::Select(ref run) = steps[0] else {
        panic!()
    };
    assert!(matches!(steps[4], Step::List(_)));
    for b in [false, true] {
        let mut cells = vec![Slot::scalar(Value::Bit(b)); 8];
        cells[if b { 1 } else { 2 }] = Slot::List(lists::List::leaf(vec![Value::Bit(b)]));
        let mut choices = Choices::default();
        choices.offer(0..8, 3, 7, true, 8, Default::default());
        assert_eq!(run.execute(code.image(), &mut cells, &mut choices), Some(4));
        for field in &cells[3..7] {
            let Slot::List(xs) = field else { panic!() };
            assert_eq!(xs.slice(), &[Value::Bit(b)]);
        }
        choices.resolve(8, true, &mut cells);
        assert!(cells[3..7].iter().all(|x| x.atom().is_some()));
    }
}

#[test]
fn an_assignment_observes_only_the_live_arm_and_logs_after_acceptance() {
    let code = program(false);
    let mut steps = [Step::Eval(2)];
    code.group_selections(&mut steps, |_| true);
    let Step::Assign(assignment) = steps[0] else {
        panic!()
    };
    let bit = |b| Slot::scalar(Value::Bit(b));
    let mut cells = vec![bit(false), Slot::List(lists::List::leaf(vec![])), bit(true)];
    let mut choices = Choices::default();
    choices.offer(0..4, 2, 3, true, 4, Default::default());
    let mut notified = Vec::new();
    let rejected = assignment.execute(code.image(), &mut cells, &mut choices, &mut |i, x| {
        notified.push((i, x.clone()));
        None
    });
    assert_eq!(rejected, None);
    assert_eq!(notified, [(Some(2), Value::Num((-2).into()))]);
    assert_eq!(cells[2].atom().unwrap().value, Value::Bit(true));
    // A rejected assignment must not have saved the previous true value.
    cells[2] = bit(false);
    assert_eq!(
        assignment.execute(code.image(), &mut cells, &mut choices, &mut |_, _| Some(())),
        Some(Stored::Other)
    );
    assert_eq!(cells[2].atom().unwrap().value, Value::Num((-2).into()));
    choices.resolve(4, true, &mut cells);
    assert_eq!(cells[2].atom().unwrap().value, Value::Bit(false));
    cells[0] = bit(true);
    assert_eq!(
        assignment.execute(code.image(), &mut cells, &mut choices, &mut |_, _| panic!(
            "invalid source"
        )),
        None
    );
}

#[test]
fn a_prefix_assignment_retains_the_old_value_only_after_publication() {
    let code = program(true);
    let mut steps = [Step::Eval(2)];
    code.group_selections(&mut steps, |_| true);
    let Step::Assign(copy) = steps[0] else {
        panic!()
    };
    let number = |n: i64| Slot::scalar(Value::Num(n.into()));
    let mut cells = [Slot::scalar(Value::Bit(true)), number(8), number(12)];
    let mut choices = Choices::default();
    choices.offer(0..4, 2, 3, true, 4, Default::default());
    let denied = copy.execute(code.image(), &mut cells, &mut choices, &mut |i, x| {
        assert_eq!(i, Some(2));
        assert_eq!(*x, Value::Num(8.into()));
        None
    });
    assert_eq!(denied, None);
    assert_eq!(cells[2].atom().unwrap().value, Value::Num(12.into()));
    cells[2] = number(16);
    for n in [17, -8, i64::MAX] {
        cells[1] = number(n);
        copy.execute(code.image(), &mut cells, &mut choices, &mut |_, _| Some(()))
            .unwrap();
        assert_eq!(cells[2].atom().unwrap().value, Value::Num(n.into()));
    }
    choices.resolve(4, true, &mut cells);
    assert_eq!(cells[2].atom().unwrap().value, Value::Num(16.into()));
    assert_eq!(cells[1].atom().unwrap().value, Value::Num(i64::MAX.into()));
}

#[test]
fn literal_rebinding_and_reads_within_a_batch_use_the_live_image_and_prefix() {
    use crate::recursive::branch::Links;
    let function = Function {
        bindings: vec![
            Expr::Literal(Value::Text("before".into())),
            Expr::Read(1),
            Expr::Read(2),
            Expr::Read(3),
            Expr::Read(4),
            Expr::Read(5),
        ],
        body: Expr::Literal(Value::Bit(false)),
    };
    let code = Program::prepare_script(vec![function], Links::default(), None)
        .unwrap()
        .link()
        .unwrap();
    each_storage(code, |mut code| {
        let mut ops = (0..6).map(Step::Eval).collect::<Vec<_>>();
        code.group_selections(&mut ops, |i| i < 5);
        assert!(matches!(ops[0], Step::Select(_)));
        assert!(matches!(ops[5], Step::Eval(5)));
        let mut single = [Step::Eval(0)];
        code.group_selections(&mut single, |_| true);
        assert!(matches!(single[0], Step::Assign(_)));
        for value in ["after", "もう一度"] {
            assert!(code.rebind_text(0, &[value.into()]));
            for sequence in [&ops[..], &single[..]] {
                let mut writes = vec![];
                let result = code.run_script(
                    sequence,
                    1,
                    None,
                    None,
                    |_, _| None,
                    |i, v| {
                        writes.push((i, v.clone()));
                        Some(())
                    },
                );
                assert!(matches!(result, Some(crate::fatal::Exit::Return(_))));
                assert_eq!(
                    writes,
                    [(Some(sequence.len() - 1), Value::Text(value.into()))]
                );
            }
        }
    });
}

#[test]
fn replay_checks_both_operands_and_every_interior_entry() {
    let code = program(true);
    let mut ops = (0..8).map(Step::Eval).collect::<Vec<_>>();
    let private = |i| i != 6;
    code.group_selections(&mut ops, private);
    let replay = code.replay_assignments(&ops, private).unwrap();
    assert!(
        replay
            .iter()
            .enumerate()
            .all(|(n, op)| matches!(op,Step::Eval(i) if *i==n))
    );
    assert!(code.replay_assignments(&ops, |i| i != 7).is_none());
    let mut tampered = ops.clone();
    let Step::Assign(a) = &mut tampered[7] else {
        panic!()
    };
    a.sources[0] = a.sources[1];
    assert!(code.replay_assignments(&tampered, private).is_none());
    ops[4] = Step::Eval(3);
    assert!(code.replay_assignments(&ops, private).is_none());
}

fn binary_program(op: Op, left: Value, right: Value, literals: u8) -> Program {
    use crate::recursive::branch::Links;

    let a = if literals & 1 == 0 {
        Expr::Read(1)
    } else {
        Expr::Literal(left.clone())
    };
    let b = if literals & 2 == 0 {
        Expr::Read(2)
    } else {
        Expr::Literal(right.clone())
    };
    let function = Function {
        bindings: vec![
            Expr::Literal(left),
            Expr::Literal(right),
            Expr::Binary(op, Box::new(a), Box::new(b)),
        ],
        body: Expr::Literal(Value::Bit(false)),
    };
    Program::prepare_script(vec![function], Links::default(), None)
        .unwrap()
        .link()
        .unwrap()
}

fn observe_binary(
    code: &Program,
    steps: &[Step],
    reject: bool,
) -> (Option<Exit<super::super::Outcome>>, Vec<Value>) {
    let mut values = Vec::new();
    let result = code.run_script(
        steps,
        1,
        None,
        None,
        |_, _| None,
        |i, v| {
            if i == Some(2) {
                values.push(v.clone());
                if reject {
                    return None;
                }
            }
            Some(())
        },
    );
    (result, values)
}

#[test]
fn binary_steps_preserve_operand_order_abort_and_publications() {
    use crate::recursive::branch::Arithmetic;
    use num_bigint::BigInt;
    let int = |x: i32| Value::Num(x.into());
    for (op, x, y) in [
        (Op::Sub, Value::Num(BigInt::from(1) << 173usize), int(-9)),
        (Op::Less, int(-10), int(0)),
        (Op::Div, int(17), int(0)),
        (
            Op::TextEq,
            Value::Text("雨".into()),
            Value::Text("雪".into()),
        ),
        (
            Op::TextEq,
            Value::Text("雨".into()),
            Value::Text("雨".into()),
        ),
        (
            Op::Real(Arithmetic::Div),
            Value::float(-0.0),
            Value::float(3.0),
        ),
        (
            Op::Real(Arithmetic::Mul),
            Value::float(0.0),
            Value::float(f64::INFINITY),
        ),
        (
            Op::TextLess,
            Value::Text("雪".into()),
            Value::Text("雨".into()),
        ),
    ] {
        for literals in 0..4 {
            let p = binary_program(op, x.clone(), y.clone(), literals);
            let original = [Step::Eval(0), Step::Eval(1), Step::Eval(2)];
            let mut steps = original.clone();
            p.group_selections(&mut steps, |i| i == 2);
            assert!(matches!(steps[2], Step::Binary(_)), "{op:?}, {literals}");
            assert!(p.replay_assignments(&steps, |i| i == 2).is_some());
            assert!(p.replay_assignments(&steps, |_| false).is_none());
            for reject in [false, true] {
                let reference = observe_binary(&p, &original, reject);
                assert_eq!(observe_binary(&p, &steps, reject), reference);
                if op == Op::Div {
                    assert!(matches!(reference.0, Some(Exit::Abort(_))));
                    assert!(reference.1.is_empty());
                } else {
                    assert_eq!(reference.1.len(), 1);
                    assert_eq!(reference.0.is_none(), reject);
                }
            }
            let Step::Binary(b) = &mut steps[2] else {
                unreachable!()
            };
            b.op = Op::Add;
            assert!(p.replay_assignments(&steps, |_| true).is_none());
        }
    }
}

#[test]
fn prepared_binary_reads_the_current_prefix_and_skips_append() {
    let text = |x: &str| Value::Text(x.into());
    let p = binary_program(Op::TextEq, text("old"), text("new"), 2);
    each_storage(p, |mut p| {
        let original = [Step::Eval(0), Step::Eval(1), Step::Eval(2)];
        let mut steps = original.clone();
        p.group_selections(&mut steps, |_| true);
        assert!(matches!(steps[2], Step::Binary(_)));
        for (name, expected) in [("old", false), ("new", true), ("他", false)] {
            assert!(p.rebind_text(0, &[name.into()]));
            let (result, values) = observe_binary(&p, &steps, false);
            assert!(matches!(result, Some(Exit::Return(_))));
            assert_eq!(values, [Value::Bit(expected)]);
        }
        // Even changing a literal at its instruction position must not
        // expose an obsolete value through the prepared tape.
        let at = p.image().public() + 2;
        p.executable.0.bodies.code_mut(at).unwrap()[1] = I::Push(text("他"));
        assert_eq!(observe_binary(&p, &steps, false).1, [Value::Bit(true)]);
        assert!(p.replay_assignments(&steps, |_| true).is_some());
        let append = binary_program(Op::Append, text("left"), text("right"), 0);
        let mut steps = original.clone();
        append.group_selections(&mut steps, |_| true);
        assert!(matches!(steps[2], Step::Eval(2)));
        let mut steps = original;
        p.group_selections(&mut steps, |i| i != 2);
        assert!(matches!(steps[2], Step::Eval(2)));
    });
}

#[test]
fn inline_text_compares_bytes_and_tracks_binary_edits() {
    use super::super::{Atom, LiveTag};
    use crate::effect::nominal::Key;

    #[cfg(target_pointer_width = "64")]
    assert!(size_of::<Step>() <= 32);
    let text = |x: &str| Value::Text(x.into());
    for rhs in ["", "\0", "é", "e\u{301}", "雨雪風月ab", "雨雪風月abc"] {
        let code = binary_program(Op::TextEq, text(""), text(rhs), 2);
        each_storage(code, |mut p| {
            let original = [Step::Eval(0), Step::Eval(1), Step::Eval(2)];
            let mut steps = original.clone();
            p.group_selections(&mut steps, |_| true);
            let Step::Binary(op) = steps[2] else { panic!() };
            let inline = matches!(op.inputs, Inputs::TextEq { .. });
            assert!(!p.rebind_text(1, &["unused".into(), "invalid".into()]));
            assert!(p.image().bodies.binary_literals_intact());
            assert!(p.replay_assignments(&steps, |_| true).is_some());
            assert_eq!(inline, rhs.len() <= INLINE_BYTES);
            for input in [rhs, "", "é", "e\u{301}", "\0", "雨雪風月ac"] {
                assert!(p.rebind_text(0, &[input.into()]));
                assert!(p.image().bodies.binary_literals_intact());
                assert_eq!(
                    observe_binary(&p, &steps, false),
                    observe_binary(&p, &original, false)
                );
                assert!(p.replay_assignments(&steps, |_| true).is_some());
            }
            if inline {
                let cells = [
                    Slot::Atom(Atom {
                        value: text(rhs),
                        tag: Some(LiveTag::new(Key { owner: 7, tag: 1 })),
                    }),
                    Slot::scalar(text(rhs)),
                ];
                assert!(op.evaluate(p.image(), &cells).is_none());
                assert!(op.evaluate(p.image(), &[]).is_none());
                let mut bad = steps.clone();
                let Step::Binary(ref mut altered) = bad[2] else {
                    panic!()
                };
                let Inputs::TextEq { ref mut bytes, .. } = altered.inputs else {
                    panic!()
                };
                bytes[0] ^= 1;
                assert!(p.replay_assignments(&bad, |_| true).is_none());
            }
            let at = p.image().public() + 2;
            let longer = "雨雪風月abc!";
            p.executable.0.bodies.code_mut(at).unwrap()[1] = I::Push(text(longer));
            assert!(p.rebind_text(0, &[longer.into()]));
            assert_eq!(observe_binary(&p, &steps, false).1, [Value::Bit(true)]);
            assert!(p.replay_assignments(&steps, |_| true).is_some());
            let mut rebuilt = original;
            p.group_selections(&mut rebuilt, |_| true);
            assert!(matches!(
                rebuilt[2],
                Step::Binary(Binary {
                    inputs: Inputs::Pair(_),
                    ..
                })
            ));
        });
    }
}

#[test]
fn a_tagged_operand_defers_to_the_stack_machine_without_a_write() {
    use super::super::{Atom, LiveTag, Machine};
    use crate::effect::nominal::Key;
    let n = |i: i32| Value::Num(i.into());
    let p = binary_program(Op::Sub, n(10), n(4), 0);
    let mut steps = [Step::Eval(2)];
    p.group_selections(&mut steps, |_| true);
    let Step::Binary(ref op) = steps[0] else {
        panic!()
    };
    let tag = Key { owner: 7, tag: 1 };
    let mut m = Machine::default();
    m.stack = vec![
        Slot::Atom(Atom {
            tag: Some(LiveTag::new(tag)),
            value: n(12),
        }),
        Slot::scalar(n(5)),
        Slot::scalar(n(0)),
    ];
    let body = p.image().bodies.at(p.image().public() + 2);
    assert!(op.evaluate(p.image(), &m.stack).is_none());
    assert!(m.direct(body, 0).is_none());
    let Some(Exit::Return(Some(out))) = m.eval_at(&p.executable, body, Value::Bit(false), 1, 0)
    else {
        panic!()
    };
    assert_eq!(out.atom().unwrap().value, n(7));
    assert_eq!(m.stack.len(), 3);
    assert_eq!(
        m.stack[0].atom().unwrap().tag.as_ref().map(LiveTag::key),
        Some(tag)
    );
    assert_eq!(m.stack[2].atom().unwrap().value, n(0));
}

#[test]
fn boolean_arms_observe_rebound_guards_in_assignments_and_batches() {
    use crate::recursive::branch::Links;
    let text = |s: &str| Expr::Literal(Value::Text(s.into()));
    let bit = |b| Expr::Literal(Value::Bit(b));
    let mut bindings = vec![
        text("start"),
        Expr::Binary(Op::TextEq, Box::new(Expr::Read(1)), Box::new(text("yes"))),
    ];
    for i in 0..4 {
        bindings.push(Expr::Branch(
            Box::new(Expr::Read(2)),
            Box::new(bit(i % 2 == 0)),
            Box::new(bit(i % 2 != 0)),
        ));
    }
    bindings.extend((3..=6).map(Expr::Read));
    let entry = Function {
        bindings,
        body: bit(false),
    };
    let mut code = Program::prepare_script(vec![entry], Links::default(), None)
        .unwrap()
        .link()
        .unwrap();
    let original = (0..10).map(Step::Eval).collect::<Vec<_>>();
    for end in [3, 6] {
        let private = |i| i < end;
        let mut steps = original.clone();
        code.group_selections(&mut steps, private);
        let arms = match &steps[2] {
            Step::Assign(a) if end == 3 => a.sources,
            Step::Select(run) if end == 6 => {
                let Selection::Pairs(run) = run.as_ref() else {
                    panic!()
                };
                run.fields[0]
            }
            _ => panic!("missing conditional assignment"),
        };
        assert!(matches!(arms, [Source::Bit(false), Source::Bit(true)]));
        assert!(code.replay_assignments(&steps, private).is_some());
        assert!(!code.rebind_text(2, &["no".into()]));
        for name in ["yes", "no", "yes"] {
            assert!(code.rebind_text(0, &[name.into()]));
            let observe = |ops: &[Step]| {
                let mut out = Vec::new();
                let result = code.run_script(
                    ops,
                    1,
                    None,
                    None,
                    |_, _| None,
                    |i, value| {
                        if i? >= 6 {
                            out.push(value.clone());
                        }
                        Some(())
                    },
                );
                assert!(matches!(result, Some(Exit::Return(_))));
                out
            };
            let values = observe(&steps);
            assert_eq!(values, observe(&original));
            assert_eq!(values[0], Value::Bit(name == "yes"));
        }
        // Even the unselected arm must still match the checked image.
        let unselected = match &mut steps[2] {
            Step::Assign(a) => &mut a.sources[0],
            Step::Select(run) => {
                let Selection::Pairs(run) = run.as_mut() else {
                    panic!()
                };
                &mut run.fields[0][0]
            }
            _ => unreachable!(),
        };
        *unselected = Source::Bit(true);
        assert!(code.replay_assignments(&steps, private).is_none());
    }
}

#[test]
fn private_stores_skip_only_inert_notifications_in_script_sessions() {
    use crate::recursive::branch::{Links, deferred::Session};
    let num = |n: i32| Expr::Literal(Value::Num(n.into()));
    for op in [Op::Sub, Op::Div, Op::Less, Op::Greater] {
        let entry = Function {
            bindings: vec![
                num(9),
                num(0),
                Expr::Binary(op, Box::new(Expr::Read(1)), Box::new(Expr::Read(2))),
                Expr::Read(3),
                Expr::Read(4),
            ],
            body: num(0),
        };
        let p = Program::prepare_script(vec![entry], Links::default(), None)
            .unwrap()
            .link()
            .unwrap();
        let mut original = (0..5).map(Step::Eval).collect::<Vec<_>>();
        if matches!(op, Op::Less | Op::Greater) {
            // Test the copied result and either skip or publish the last value.
            original.insert(4, Step::Unless { test: 3, target: 6 });
        }
        let mut steps = original.clone();
        p.group_selections(&mut steps, |i| i < 4);
        assert!(matches!(
            &steps[..],
            [
                Step::Assign(_),
                Step::Assign(_),
                Step::Binary(_),
                Step::Assign(_),
                ..
            ]
        ));
        for accept in [true, false] {
            let mut expected = vec![];
            let reference = p.run_script(
                &original,
                1,
                None,
                None,
                |_, _| None,
                |i, value| {
                    if i? < 4 {
                        return Some(());
                    }
                    expected.push((i, value.clone()));
                    accept.then_some(())
                },
            );
            let mut seen = vec![];
            let result = p.run_session::<false>(
                &crate::recursive::branch::Tape::fixed(steps.clone()),
                |_| false,
                1,
                None,
                None,
                Session::Collect(&mut Vec::new()),
                |_, _, _| {},
                |_, _| None,
                |i, value| {
                    seen.push((i, value.clone()));
                    accept.then_some(())
                },
            );
            assert_eq!(result, reference);
            assert_eq!(seen, expected);
            if op == Op::Div {
                assert!(matches!(result, Some(Exit::Abort(_))));
                assert!(seen.is_empty());
            } else if op == Op::Less {
                assert!(matches!(result, Some(Exit::Return(_))));
                assert!(seen.is_empty());
            } else {
                let value = if op == Op::Greater {
                    Value::Bit(true)
                } else {
                    Value::Num(9.into())
                };
                assert_eq!(seen, [(Some(4), value)]);
                assert_eq!(result.is_some(), accept);
            }
        }
    }
}

#[test]
fn bit_stores_preserve_the_first_snapshot_and_clear_tags() {
    use super::super::{Atom, LiveTag};
    let p = program(true);
    let mut steps = [Step::Eval(0)];
    p.group_selections(&mut steps, |_| true);
    let Step::Assign(set) = steps[0] else {
        panic!()
    };
    for tag in [None, Some(LiveTag::Inline { owner: 3, tag: 2 })] {
        // Writing the same bit must still save the old register.
        let mut cells = [Slot::Atom(Atom {
            tag: tag.clone(),
            value: Value::Bit(true),
        })];
        let mut choices = Choices::default();
        choices.offer(0..2, 0, 1, true, 2, Default::default());
        set.execute(p.image(), &mut cells, &mut choices, &mut |_, _| Some(()))
            .unwrap();
        assert!(cells[0].atom().unwrap().tag.is_none());
        cells[0] = Slot::scalar(Value::Bit(false));
        choices.resolve(2, true, &mut cells);
        let old = cells[0].atom().unwrap();
        assert_eq!(old.tag, tag);
        assert_eq!(old.value, Value::Bit(true));
    }
}

#[test]
fn guards_keep_independent_entry_points_operands_and_later_reads() {
    use crate::recursive::branch::Links;
    let num = |n: i32| Expr::Literal(Value::Num(n.into()));
    for op in [Op::Greater, Op::Less] {
        let entry = Function {
            bindings: vec![
                Expr::Literal(Value::Bit(op == Op::Less)),
                num(9),
                num(0),
                Expr::Binary(op, Box::new(Expr::Read(2)), Box::new(Expr::Read(3))),
                num(1),
                Expr::Read(4),
            ],
            body: num(0),
        };
        let p = Program::prepare_script(vec![entry], Links::default(), None)
            .unwrap()
            .link()
            .unwrap();
        for test in [0, 3] {
            for bypass in [false, true] {
                let mut steps = (0..4).map(Step::Eval).collect::<Vec<_>>();
                if bypass {
                    steps.insert(3, Step::Jump(5));
                }
                steps.push(Step::Unless {
                    test,
                    target: steps.len() + 2,
                });
                steps.extend([Step::Eval(4), Step::Eval(5)]);
                let mut grouped = steps.clone();
                p.group_selections(&mut grouped, |i| i < 4);
                assert!(matches!(grouped[3 + usize::from(bypass)], Step::Binary(_)));
                let run = |tape: &[Step]| {
                    let mut events = Vec::new();
                    let result = p.run_script(
                        tape,
                        1,
                        None,
                        None,
                        |_, _| None,
                        |i, v| {
                            events.push((i?, v.clone()));
                            Some(())
                        },
                    );
                    assert!(matches!(result, Some(Exit::Return(_))));
                    events
                };
                let events = run(&grouped);
                assert_eq!(events, run(&steps));
                assert_eq!(
                    events.last(),
                    Some(&(5, Value::Bit(!bypass && op == Op::Greater)))
                );
            }
        }
    }
}

mod blocks;
mod chains;
mod guards;
mod integers;
mod runs;
