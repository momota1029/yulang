//! Compare direct entry and taken edges with the ungrouped script.
use super::*;
use crate::recursive::branch::{Links, Outcome, handlers::Kind};

fn conditions(first: bool) -> Program {
    let bit = |b| Expr::Literal(Value::Bit(b));
    let num = |n: i32| Expr::Literal(Value::Num(n.into()));
    Program::prepare_script(
        vec![Function {
            bindings: vec![
                bit(first),
                bit(true),
                Expr::Branch(
                    Box::new(Expr::Read(1)),
                    Box::new(Expr::Read(2)),
                    Box::new(bit(false)),
                ),
                Expr::Branch(Box::new(Expr::Read(3)), Box::new(num(9)), Box::new(num(7))),
                Expr::Read(4),
                bit(true),
                bit(true),
                Expr::Branch(
                    Box::new(Expr::Read(3)),
                    Box::new(bit(false)),
                    Box::new(bit(true)),
                ),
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

fn compare(p: &Program, mut raw: Vec<Step>, reject: Option<usize>) -> Vec<Value> {
    assert!(p.check_steps(&mut raw, |_| Kind::Scalar));
    let mut grouped = raw.clone();
    p.group_selections(&mut grouped, |i| i < 4 || i == 7);
    for (before, after) in raw.iter().zip(&grouped) {
        if let Step::Eval(i @ (2 | 3 | 7)) = *before {
            let test = if i == 2 { 0 } else { 2 };
            assert!(matches!(after, Step::Assign(a) if a.test == Some(test)));
        }
    }
    let run = |steps: &[Step]| {
        let mut writes = vec![];
        let result = p.run_script(
            steps,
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
    let (result, writes) = run(&grouped);
    let (reference, events) = run(&raw);
    assert_eq!(writes, events);
    assert_eq!(result, reference);
    if let Some(i) = reject {
        assert!(result.is_none());
        assert_eq!(writes.last().unwrap().0, Some(i));
    } else {
        assert!(matches!(result, Some(Exit::Return(Outcome::Value(_)))));
    }
    writes.into_iter().map(|(_, v)| v).collect()
}

#[test]
fn guard_chains_observe_each_write_and_stop_at_the_first_rejection() {
    for first in [false, true] {
        each_storage(conditions(first), |p| {
            let steps = vec![
                Step::Eval(0),
                Step::Eval(1),
                Step::Unless { test: 0, target: 4 },
                Step::Jump(4),
                Step::Eval(2),
                Step::Unless { test: 2, target: 7 },
                Step::Jump(7),
                Step::Eval(3),
                Step::Eval(4),
            ];
            let expected = Value::Num(if first { 9 } else { 7 }.into());
            assert_eq!(compare(&p, steps.clone(), None).last(), Some(&expected));
            for i in [2, 3] {
                assert_eq!(compare(&p, steps.clone(), Some(i)).len(), i + 1);
            }
        });
    }
}

#[test]
fn a_shared_target_reads_its_own_condition_on_every_other_entry() {
    each_storage(conditions(false), |p| {
        for entry in [
            Step::Unless { test: 0, target: 4 },
            Step::Unless { test: 2, target: 4 },
            Step::Jump(4),
        ] {
            let steps = vec![
                Step::Eval(0),
                Step::Eval(1),
                Step::Set { to: 2, from: 1 },
                entry,
                Step::Eval(3),
                Step::Eval(4),
            ];
            assert_eq!(compare(&p, steps, None).last(), Some(&Value::Num(9.into())));
        }
    });
}

#[test]
fn a_known_false_condition_can_select_a_true_literal() {
    each_storage(conditions(false), |p| {
        for (from, expected) in [(0, true), (1, false)] {
            let steps = vec![
                Step::Eval(0),
                Step::Eval(1),
                Step::Set { to: 2, from },
                Step::Unless { test: 2, target: 5 },
                Step::Jump(5),
                Step::Eval(7),
            ];
            assert_eq!(compare(&p, steps, None).last(), Some(&Value::Bit(expected)));
        }
    });
}

#[test]
fn a_taken_guard_keeps_the_original_choice_snapshot_across_both_writes() {
    each_storage(conditions(false), |p| {
        for stop in [true, false] {
            let steps = vec![
                Step::Eval(0),
                Step::Eval(1),
                Step::Set { to: 2, from: 1 },
                Step::Eval(3),
                Step::Eval(5),
                Step::Offer {
                    answer: 5,
                    stop,
                    end: 11,
                },
                Step::Unless { test: 0, target: 7 },
                Step::Eval(2),
                Step::Unless { test: 2, target: 9 },
                Step::Eval(3),
                Step::Eval(6),
                Step::Resolve {
                    start: 5,
                    first: 2,
                    value: 6,
                },
                // Read back both destinations. Resolve either restores
                // true and 9 or runs the alternative, which writes false and 7.
                Step::Eval(7),
                Step::Eval(4),
            ];
            let writes = compare(&p, steps, None);
            assert_eq!(writes[writes.len() - 2], Value::Bit(!stop));
            let expected = if stop { 9 } else { 7 };
            assert_eq!(writes.last(), Some(&Value::Num(expected.into())));
        }
    });
}

#[test]
fn leaving_a_choice_discards_it_before_executing_the_jump_target() {
    each_storage(conditions(false), |p| {
        // Revisit Resolve after leaving the choice. A stale frame would
        // undo the write of 7 at the target and make the last read see 9.
        let steps = vec![
            Step::Eval(0),
            Step::Eval(1),
            Step::Set { to: 2, from: 1 },
            Step::Eval(3),
            Step::Eval(5),
            Step::Eval(6),
            Step::Offer {
                answer: 5,
                stop: true,
                end: 9,
            },
            Step::Unless {
                test: 0,
                target: 12,
            },
            Step::Jump(9),
            Step::Resolve {
                start: 6,
                first: 2,
                value: 6,
            },
            Step::Eval(4),
            Step::Jump(15),
            Step::Eval(2),
            Step::Eval(3),
            Step::Jump(9),
        ];
        assert_eq!(compare(&p, steps, None).last(), Some(&Value::Num(7.into())));
    });
}
