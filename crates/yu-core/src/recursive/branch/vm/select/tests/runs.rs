//! Compare the local loops with the ordinary dispatcher. In a straight
//! line with no handlers or choices, jumping to the next PC is inert.
use super::*;
use crate::recursive::branch::{Links, Outcome, Tape, deferred::Session, handlers::Kind};

fn numbers() -> Program {
    let mut bindings = (0..7)
        .map(|n: i32| Expr::Literal(Value::Num(n.into())))
        .collect::<Vec<_>>();
    bindings.push(Expr::Read(7));
    bindings.push(Expr::Literal(Value::Float(0)));
    bindings.push(Expr::Literal(Value::Float(0)));
    bindings.push(Expr::Read(10));
    bindings.extend([true, true].map(|b| Expr::Literal(Value::Bit(b))));
    Program::prepare_script(
        vec![Function {
            bindings,
            body: Expr::Literal(Value::Bit(false)),
        }],
        Links::default(),
        None,
    )
    .unwrap()
    .link()
    .unwrap()
}

fn list(to: usize, op: lists::Op) -> Step {
    Step::List(Box::new(lists::Instruction { to, cast: None, op }))
}

fn compare(code: &Program, mut steps: Vec<Step>) -> (Option<Exit<Outcome>>, Vec<Value>) {
    let mut split = Vec::new();
    for step in &steps {
        split.push(step.clone());
        split.push(Step::Jump(split.len() + 1));
    }
    let run = |steps: &mut [Step]| {
        assert!(code.check_steps(steps, |i| if matches!(i, 3 | 4 | 8) {
            Kind::List
        } else {
            Kind::Scalar
        }));
        let mut seen = vec![];
        let result = code.run_script(
            steps,
            1,
            None,
            None,
            |_, _| None,
            |_, v| {
                seen.push(v.clone());
                Some(())
            },
        );
        (result, seen)
    };
    let expected = run(&mut split);
    assert_eq!(run(&mut steps), expected);
    expected
}

#[test]
fn list_runs_keep_conversions_sequential_writes_and_the_first_error() {
    use lists::Op::{Alias, Pack, Read, Walk};
    each_storage(numbers(), |p| {
        for key in [0, 2] {
            let (result, seen) = compare(
                &p,
                vec![
                    Step::Eval(0),
                    Step::Eval(1),
                    Step::Eval(2),
                    list(3, Pack(vec![1, 2])),
                    list(4, Alias(3)),
                    list(4, Alias(4)),
                    list(5, Walk(4, key)),
                    Step::List(Box::new(lists::Instruction {
                        to: 8,
                        cast: Some(Base::Float),
                        op: Alias(4),
                    })),
                    list(9, Read(8, 0)),
                    Step::Eval(10),
                ],
            );
            if key == 0 {
                assert!(matches!(result, Some(Exit::Return(_))));
                assert_eq!(seen.last(), Some(&Value::Float(1.0f64.to_bits())));
            } else {
                assert!(matches!(result, Some(Exit::Abort(_))));
                assert_eq!(seen.len(), 3);
            }
        }
    });
}

#[test]
fn sets_can_enter_mid_run_and_read_the_updated_prefix() {
    each_storage(numbers(), |p| {
        let steps = vec![
            Step::Eval(1),
            Step::Eval(2),
            Step::Set { to: 2, from: 1 },
            Step::Set { to: 5, from: 2 },
            Step::Set { to: 5, from: 5 },
            Step::Set { to: 6, from: 5 },
            Step::Eval(7),
        ];
        let (_, seen) = compare(&p, steps.clone());
        assert_eq!(seen.last(), Some(&Value::Num(1.into())));
        let mut middle = steps;
        middle.insert(2, Step::Jump(4));
        let mut output = vec![];
        let result = p.run_script(
            &middle,
            1,
            None,
            None,
            |_, _| None,
            |_, v| {
                output.push(v.clone());
                Some(())
            },
        );
        assert!(matches!(result, Some(Exit::Return(_))));
        assert_eq!(output.last(), Some(&Value::Num(2.into())));
    });
}

#[test]
fn a_list_run_stops_to_prepare_a_cold_selection_and_allows_reentry() {
    each_storage(program(true), |p| {
        let mut steps = vec![Step::Jump(1100); 1100];
        steps[0] = Step::Eval(0);
        steps[1] = Step::Eval(1);
        steps[2] = Step::Jump(127);
        steps[127] = list(2, lists::Op::Pack(vec![1]));
        for to in 3..7 {
            steps[128 + to - 3] = list(
                to,
                lists::Op::Select {
                    test: 0,
                    yes: to - 1,
                    no: 2,
                },
            );
        }
        steps[132] = list(7, lists::Op::Length(6));
        assert!(p.check_steps(&mut steps, |i| if (2..7).contains(&i) {
            Kind::List
        } else {
            Kind::Scalar
        }));
        let tape = Tape::prepare(&p, steps, |_| true);
        let run = || {
            p.run_session::<false>(
                &tape,
                |_| true,
                1,
                None,
                None,
                Session::Collect(&mut vec![]),
                |_, _, _| {},
                |_, _| None,
                |_, _| Some(()),
            )
        };
        let held = tape.read();
        assert!(matches!(run(), Some(Exit::Return(_))));
        assert!(tape.pending(128));
        drop(held);
        assert!(matches!(run(), Some(Exit::Return(_))));
        assert!(matches!(tape.read()[128], Step::Select(_)));
        assert!(matches!(run(), Some(Exit::Return(_))));
    });
}

#[test]
fn the_first_alias_snapshot_survives_a_second_write_and_choice_reentry() {
    use lists::Op::{Alias, Pack, Read};
    each_storage(numbers(), |p| {
        // With stop=false the same suffix runs again after the undo.
        // Publish the value both inside and after the alternatives.
        for stop in [true, false] {
            let mut steps = vec![
                Step::Eval(0),
                Step::Eval(1),
                Step::Eval(2),
                list(3, Pack(vec![1])),
                list(4, Pack(vec![2])),
                Step::Eval(11),
                Step::Offer {
                    answer: 11,
                    stop,
                    end: 12,
                },
                list(4, Alias(3)),
                list(4, Alias(4)),
                list(6, Read(4, 0)),
                Step::Eval(7),
                Step::Eval(12),
                Step::Resolve {
                    start: 6,
                    first: 3,
                    value: 12,
                },
                list(6, Read(4, 0)),
                Step::Eval(7),
            ];
            assert!(p.check_steps(&mut steps, |i| if matches!(i, 3 | 4) {
                Kind::List
            } else {
                Kind::Scalar
            }));
            let mut values = vec![];
            let result = p.run_script(
                &steps,
                1,
                None,
                None,
                |_, _| None,
                |i, v| {
                    if i == Some(7) {
                        values.push(v.clone())
                    }
                    Some(())
                },
            );
            assert!(matches!(result, Some(Exit::Return(_))));
            let one = Value::Num(1.into());
            if stop {
                assert_eq!(values, [one, Value::Num(2.into())]);
            } else {
                assert_eq!(values, [one.clone(), one.clone(), one]);
            }
        }
    });
}
