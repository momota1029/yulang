use super::*;
use crate::recursive::branch::{
    Links, Outcome, Tape,
    deferred::{Body, Scratch, Session},
    handlers::Kind,
};

fn texts() -> Program {
    Program::prepare_script(
        vec![Function {
            bindings: vec![
                Expr::Literal(Value::Text("first".into())),
                Expr::Read(1),
                Expr::Read(2),
                Expr::Read(3),
                Expr::Read(4),
                Expr::Read(5),
            ],
            body: Expr::Literal(Value::Bit(false)),
        }],
        Links::default(),
        None,
    )
    .unwrap()
    .link()
    .unwrap()
}

fn run(code: &Program, tape: &Tape, private: impl Fn(usize) -> bool) -> Vec<Value> {
    let mut output = vec![];
    let result = code.run_session::<false>(
        tape,
        &private,
        1,
        None,
        None,
        Session::Collect(&mut vec![]),
        |_, _, _| {},
        |_, _| None,
        |i, value| {
            if !private(i?) {
                output.push(value.clone());
            }
            Some(())
        },
    );
    assert!(matches!(result, Some(Exit::Return(Outcome::Value(_)))));
    output
}

#[test]
fn skipped_blocks_stay_cold_and_reentry_preserves_the_original_tape() {
    each_storage(texts(), |mut code| {
        let mut steps = vec![Step::Eval(0); 2048];
        let first = steps.len() - 6;
        steps[0] = Step::Jump(first);
        for (i, step) in steps[first..].iter_mut().enumerate() {
            *step = Step::Eval(i);
        }
        assert!(code.check_steps(&mut steps, |_| Kind::Scalar));
        let private = |i| i < 5;
        let tape = Tape::prepare(&code, steps, private);
        assert!(tape.pending(first));
        // A writer called from a live session may run this script again.
        let outer = tape.read();
        assert_eq!(run(&code, &tape, private), [Value::Text("first".into())]);
        assert!(tape.pending(first));
        drop(outer);
        for text in ["second", "third"] {
            assert!(code.rebind_text(0, &[text.into()]));
            assert_eq!(run(&code, &tape, private), [Value::Text(text.into())]);
            assert!(!tape.pending(first));
            assert!(tape.pending(512));
            let steps = tape.read();
            assert!(matches!(steps[first], Step::Select(_)));
            assert!(matches!(steps[first + 5], Step::Eval(5)));
            assert!(code.replay_assignments(&steps, private).is_some());
        }
    });
}

#[test]
fn entering_a_batch_across_a_block_boundary_keeps_its_head_and_suffix() {
    each_storage(program(false), |code| {
        let private = |i| i < 6;
        for head in 61..=65 {
            let mut steps = vec![Step::Jump(1100); 1100];
            steps[0] = Step::Eval(0);
            steps[1] = Step::Eval(1);
            steps[2] = Step::Jump(head + 3);
            for offset in 0..6 {
                steps[head + offset] = Step::Eval(2 + offset);
            }
            assert!(code.check_steps(&mut steps, |_| Kind::Scalar));
            let mut tape = Tape::prepare(&code, steps, private);
            for entry in [head + 3, head, head + 1] {
                tape.get_mut()[2] = Step::Jump(entry);
                assert_eq!(
                    run(&code, &tape, private),
                    [Value::Num((-6).into()), Value::Num((-7).into())]
                );
                let steps = tape.read();
                assert!(
                    matches!(&steps[head], Step::Select(batch) if batch.replay_scalar_width() == Some(4))
                );
                assert!(matches!(steps[head + 3], Step::Eval(5)));
                assert!(code.replay_assignments(&steps, private).is_some());
            }
        }
    })
}

#[test]
fn first_use_in_a_deferred_body_keeps_its_absolute_end() {
    let p = Program::prepare_script(
        vec![Function {
            bindings: vec![
                Expr::Literal(Value::Num(0.into())),
                Expr::Literal(Value::Text("body".into())),
                Expr::Literal(Value::Text("outside".into())),
            ],
            body: Expr::Literal(Value::Bit(false)),
        }],
        Links::default(),
        None,
    )
    .unwrap()
    .link()
    .unwrap();
    each_storage(p, |code| {
        let mut steps = vec![Step::Jump(1090); 1090];
        steps[0] = Step::Jump(1023);
        steps[1023] = Step::Defer(Box::new(Body {
            id: 0,
            end: 1026,
            result: 1,
            limit: 2,
            inputs: Box::new([]),
        }));
        steps[1024] = Step::Eval(1);
        steps[1026] = Step::Jump(1088);
        steps[1088] = Step::Eval(2);
        steps[1025] = Step::Eval(1);
        assert!(!code.check_steps(&mut steps, |_| Kind::Scalar));
        steps[1025] = Step::Jump(1026);
        assert!(code.check_steps(&mut steps, |_| Kind::Scalar));
        let private = |i| i != 2;
        let tape = Tape::prepare(&code, steps, private);
        let mut captures = vec![];
        let result = code.run_session::<false>(
            &tape,
            private,
            1,
            None,
            None,
            Session::Collect(&mut captures),
            |_, _, _| {},
            |_, _| None,
            |_, _| Some(()),
        );
        assert!(matches!(result, Some(Exit::Return(Outcome::Value(_)))));
        assert!(tape.pending(1024));
        let scratch = Scratch::default();
        for _ in 0..2 {
            let result = code.run_session::<false>(
                &tape,
                private,
                1,
                None,
                None,
                Session::Evaluate {
                    capture: &captures[0],
                    ask: &mut |_, _| unreachable!(),
                    error: &mut None,
                    scratch: &scratch,
                },
                |_, _, _| {},
                |_, _| None,
                |_, _| panic!("crossed deferred end"),
            );
            assert_eq!(
                result,
                Some(Exit::Return(Outcome::Value(Value::Text("body".into()))))
            );
            assert!(!tape.pending(1024));
        }
    });
}

#[test]
fn a_list_selection_can_prepare_the_first_block_it_enters() {
    each_storage(program(true), |code| {
        let list = |to, op| Step::List(Box::new(lists::Instruction { to, cast: None, op }));
        let mut steps = vec![Step::Jump(1100); 1100];
        steps[0] = Step::Eval(0);
        steps[1] = Step::Eval(1);
        steps[2] = list(2, lists::Op::Pack(vec![1]));
        steps[3] = Step::Jump(127);
        for to in 3..7 {
            steps[127 + to - 3] = list(
                to,
                lists::Op::Select {
                    test: 0,
                    yes: to - 1,
                    no: 2,
                },
            );
        }
        steps[131] = list(7, lists::Op::Length(6));
        assert!(code.check_steps(&mut steps, |i| if (2..7).contains(&i) {
            Kind::List
        } else {
            Kind::Scalar
        }));
        let tape = Tape::prepare(&code, steps, |_| true);
        assert!(run(&code, &tape, |_| true).is_empty());
        let steps = tape.read();
        let Step::Select(batch) = &steps[127] else {
            panic!()
        };
        let (test, first, fields) = batch.replay_list_fields().unwrap();
        assert_eq!((test, first, fields.len()), (0, 3, 4));
        assert!(matches!(steps[128], Step::List(_)));
    });
}

#[test]
fn a_text_guard_across_a_block_boundary_reads_the_live_input() {
    let text = |s: &str| Expr::Literal(Value::Text(s.into()));
    let bindings = vec![
        text("雪"),
        Expr::Binary(Op::TextEq, Box::new(Expr::Read(1)), Box::new(text("雪"))),
        Expr::Literal(Value::Bit(true)),
        Expr::Literal(Value::Bit(false)),
    ];
    let code = Program::prepare_script(
        vec![Function {
            bindings,
            body: Expr::Literal(Value::Bit(false)),
        }],
        Links::default(),
        None,
    )
    .unwrap()
    .link()
    .unwrap();
    each_storage(code, |mut code| {
        let mut steps = vec![Step::Jump(1100); 1100];
        steps[0] = Step::Jump(62);
        steps[62] = Step::Eval(0);
        steps[63] = Step::Eval(1);
        steps[64] = Step::Unless {
            test: 1,
            target: 128,
        };
        steps[65] = Step::Eval(2);
        steps[128] = Step::Eval(3);
        assert!(code.check_steps(&mut steps, |_| Kind::Scalar));
        let private = |i| i < 2;
        let tape = Tape::prepare(&code, steps, private);
        assert_eq!(run(&code, &tape, private), [Value::Bit(true)]);
        assert!(matches!(tape.read()[63], Step::Binary(_)));
        assert!(tape.pending(128));
        for (input, expected) in [("雨", false), ("雪", true), ("雪\0", false)] {
            assert!(code.rebind_text(0, &[input.into()]));
            assert_eq!(run(&code, &tape, private), [Value::Bit(expected)]);
        }
        assert!(!tape.pending(128));
    });
}
