use super::*;
use crate::recursive::branch::{Binding, Expr, Function};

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
        Some(())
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
    let mut code = Program::prepare_script(vec![function], Links::default(), None)
        .unwrap()
        .link()
        .unwrap();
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
