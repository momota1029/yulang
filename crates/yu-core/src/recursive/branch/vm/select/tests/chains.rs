//! Reference execution keeps each guard and each Eval as a separate step.
use super::*;
use crate::recursive::branch::{
    Links, Outcome, Tape,
    deferred::{Body, Scratch, Session},
    handlers::Kind,
};

fn select(test: usize, yes: usize) -> Expr {
    Expr::Branch(
        Box::new(Expr::Read(test)),
        Box::new(Expr::Read(yes)),
        Box::new(Expr::Literal(Value::Bit(false))),
    )
}

fn conditions(first: bool) -> Program {
    let bit = |b| Expr::Literal(Value::Bit(b));
    let next = |i| select(i, 1);
    Program::prepare_script(
        vec![Function {
            bindings: vec![
                bit(first),
                next(1),
                next(2),
                next(3),
                next(4),
                bit(true),
                bit(true),
                Expr::Read(2),
                Expr::Read(3),
                Expr::Read(4),
                bit(false),
            ],
            body: bit(false),
        }],
        Links::default(),
        None,
    )
    .unwrap()
    .link()
    .unwrap()
}

fn compare(p: &Program, raw: &mut [Step], reject: Option<usize>) -> Vec<(Option<usize>, Value)> {
    assert!(p.check_steps(raw, |_| Kind::Scalar));
    let tape = Tape::prepare(p, raw.to_vec(), |_| true);
    let steps = tape.read();
    assert!(
        steps
            .iter()
            .any(|s| matches!(s, Step::Assign(a) if a.test.is_some()))
    );
    assert!(p.replay_assignments(&steps, |_| true).is_some());
    let run = |code: &[Step]| {
        let mut writes = vec![];
        let result = p.run_script(
            code,
            1,
            None,
            None,
            |_, _| None,
            |i, v| {
                writes.push((i, v.clone()));
                (i != reject).then_some(())
            },
        );
        (result, writes)
    };
    let reference = run(raw);
    let actual = run(&steps);
    assert_eq!(reference, actual);
    assert_eq!(actual.0.is_none(), reject.is_some());
    actual.1
}

#[test]
fn shared_false_chains_preserve_interior_entries_and_refusal_order() {
    for first in [false, true] {
        each_storage(conditions(first), |p| {
            for entry in 2..=13 {
                let mut steps = vec![Step::Eval(0), Step::Jump(entry)];
                for test in 0..4 {
                    steps.push(Step::Unless {
                        test,
                        target: steps.len() + 2,
                    });
                    steps.push(Step::Eval(5));
                    steps.push(Step::Eval(test + 1));
                }
                let writes = compare(&p, &mut steps, None);
                for (slot, _) in writes {
                    let seen = compare(&p, &mut steps, slot);
                    assert_eq!(seen.last().unwrap().0, slot);
                }
            }
        });
    }
}

#[test]
fn a_true_condition_can_publish_false_and_skip_the_next_write() {
    each_storage(conditions(true), |p| {
        let mut raw = [
            Step::Eval(0),
            Step::Eval(1),
            Step::Eval(10),
            Step::Set { to: 0, from: 10 },
            Step::Unless { test: 1, target: 6 },
            Step::Eval(5),
            Step::Eval(2),
            Step::Unless { test: 2, target: 9 },
            Step::Eval(6),
            Step::Eval(3),
        ];
        // The test in 1 is true but its selected cell (0) is now false.
        let writes = compare(&p, &mut raw, None);
        assert!(writes.contains(&(Some(5), Value::Bit(true))));
        assert!(writes.contains(&(Some(2), Value::Bit(false))));
        assert!(writes.contains(&(Some(3), Value::Bit(false))));
        assert!(!writes.iter().any(|(i, _)| *i == Some(6)));
    });
}

#[test]
fn choice_rollback_and_retry_restore_all_three_destinations() {
    each_storage(conditions(false), |p| {
        for stop in [false, true] {
            let mut steps = vec![
                Step::Eval(0),
                Step::Eval(5),
                Step::Set { to: 1, from: 5 },
                Step::Set { to: 2, from: 5 },
                Step::Set { to: 3, from: 5 },
                Step::Offer {
                    answer: 5,
                    stop,
                    end: 13,
                },
                Step::Unless { test: 0, target: 7 },
                Step::Eval(1),
                Step::Unless { test: 1, target: 9 },
                Step::Eval(2),
                Step::Unless {
                    test: 2,
                    target: 11,
                },
                Step::Eval(3),
                Step::Eval(6),
                Step::Resolve {
                    start: 5,
                    first: 1,
                    value: 6,
                },
                Step::Eval(7),
                Step::Eval(8),
                Step::Eval(9),
            ];
            let writes = compare(&p, &mut steps, None);
            for (i, value) in writes.iter().rev().take(3) {
                assert!(matches!(i, Some(7..=9)));
                assert_eq!(*value, Value::Bit(stop));
            }
        }
    });
}

#[test]
fn prepared_jump_to_the_deferred_end_stops_before_the_outer_assignment() {
    let bit = |b| Expr::Literal(Value::Bit(b));
    let next = |i| select(i, 3);
    let p = Program::prepare_script(
        vec![Function {
            bindings: vec![
                Expr::Literal(Value::Num(0.into())),
                Expr::Literal(Value::Text("body".into())),
                bit(false),
                next(3),
                next(4),
                next(5),
            ],
            body: bit(false),
        }],
        Links::default(),
        None,
    )
    .unwrap()
    .link()
    .unwrap();
    each_storage(p, |p| {
        let mut raw = vec![
            Step::Defer(Box::new(Body {
                id: 0,
                end: 7,
                result: 1,
                limit: 4,
                inputs: Box::new([]),
            })),
            Step::Eval(1),
            Step::Eval(2),
            Step::Unless { test: 2, target: 4 },
            Step::Eval(3),
            Step::Unless { test: 3, target: 7 },
            Step::Jump(7),
            Step::Eval(4),
            Step::Unless { test: 4, target: 9 },
            Step::Eval(5),
        ];
        assert!(p.check_steps(&mut raw, |_| Kind::Scalar));
        let tape = Tape::prepare(&p, raw, |_| true);
        assert!(matches!(tape.read()[4], Step::Assign(_)));
        let mut captures = vec![];
        let collected = p.run_session::<true>(
            &tape,
            |_| true,
            1,
            None,
            None,
            Session::Collect(&mut captures),
            |_, _, _| {},
            |_, _| None,
            |_, _| Some(()),
        );
        assert!(matches!(collected, Some(Exit::Return(Outcome::Value(_)))));
        let mut writes = vec![];
        let result = p.run_session::<true>(
            &tape,
            |_| true,
            1,
            None,
            None,
            Session::Evaluate {
                capture: &captures[0],
                ask: &mut |_, _| unreachable!(),
                error: &mut None,
                scratch: &Scratch::default(),
            },
            |_, _, _| {},
            |_, _| None,
            |i, _| {
                writes.push(i);
                Some(())
            },
        );
        assert_eq!(writes, [Some(1), Some(2), Some(3)]);
        assert_eq!(
            result,
            Some(Exit::Return(Outcome::Value(Value::Text("body".into()))))
        );
    });
}

#[test]
fn preparation_uses_absolute_pcs_and_never_forces_the_next_block() {
    each_storage(conditions(false), |p| {
        let mut steps = vec![Step::Jump(1100); 1100];
        steps[0] = Step::Jump(123);
        steps[123] = Step::Eval(0);
        steps[124] = Step::Unless {
            test: 0,
            target: 125,
        };
        steps[125] = Step::Eval(1);
        steps[126] = Step::Unless {
            test: 1,
            target: 127,
        };
        steps[127] = Step::Eval(2);
        steps[128] = Step::Unless {
            test: 2,
            target: 129,
        };
        steps[129] = Step::Eval(3);
        assert!(p.check_steps(&mut steps, |_| Kind::Scalar));
        let tape = Tape::prepare(&p, steps, |_| true);
        let view = tape.read();
        assert!(!tape.prepare_block(&p, 123, &|_| true));
        drop(view);
        assert!(tape.prepare_block(&p, 123, &|_| true));
        assert!(tape.pending(129));
        assert!(matches!(tape.read()[125], Step::Assign(_)));
        assert!(matches!(tape.read()[129], Step::Eval(3)));
        let mut writes = vec![];
        let result = p.run_session::<true>(
            &tape,
            |_| true,
            1,
            None,
            None,
            Session::Collect(&mut vec![]),
            |_, _, _| {},
            |_, _| None,
            |i, _| {
                writes.push(i);
                Some(())
            },
        );
        assert!(matches!(result, Some(Exit::Return(Outcome::Value(_)))));
        assert_eq!(writes, [Some(0), Some(1), Some(2), Some(3)]);
        assert!(!tape.pending(129));
        assert!(p.replay_assignments(&tape.read(), |_| true).is_some());
    });
}
