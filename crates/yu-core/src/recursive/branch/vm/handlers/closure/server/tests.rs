use super::*;
use crate::{
    fatal::Exit,
    recursive::branch::{Binding, Expr, Function, Outcome, Program},
};

fn control(op: Op) -> Step {
    Step::Handler(Box::new(op))
}

fn recipe(fields: &[usize]) -> Step {
    control(Op::Closing(Closing::Recipe {
        layout: fields.iter().copied().map(Source::Cell).collect(),
    }))
}

fn send(host: HostOp, payload: usize, reply: usize) -> Send {
    Send {
        evidence: None,
        origin: None,
        operation: 42,
        payload: Some(payload),
        reply: Some(reply),
        hidden: [].into(),
        installations: [].into(),
        protected: [].into(),
        host: Some(host),
    }
}

// The first register is initialized once, then overwritten by every branch.
// Both the skipped handler and that initial value must survive each resume.
fn accept(hidden: bool, slots: &[u32]) -> (usize, Vec<u32>) {
    let literal = |n: u32| Expr::Literal(Value::Num(n.into()));
    let mut bindings = vec![literal(77); 5];
    bindings.extend([Expr::Read(5), Expr::Read(1)]);
    let layout = (0..bindings.len()).map(Binding::Value).collect::<Vec<_>>();
    let image = Program::module(
        vec![Function {
            bindings,
            body: literal(0),
        }],
        &layout,
    )
    .unwrap();
    let mut request = send(HostOp::Accept(1), 0, 1);
    if hidden {
        request.hidden = Arc::new([2]);
    }
    let mut steps = [
        Step::Eval(0),
        recipe(&[2, 3, 4]),
        control(Op::Enter(Code {
            first: 1,
            body_end: 7,
            limit: 7,
            extent: 7,
            value: None,
            out: None,
            after: 10,
            collect: None,
            snapshot: true,
            initial: Box::new([]),
            clauses: vec![Clause {
                operation: 42,
                payload: Some(2),
                entry: 9,
            }],
        })),
        control(Op::Perform(request)),
        control(Op::Closing(Closing::Open {
            from: 1,
            tag: 1,
            other: vec![],
            first: 2,
            hit: None,
        })),
        Step::Eval(5),
        Step::Eval(6),
        Step::Set { to: 0, from: 2 },
        control(Op::Yield(2)),
        control(Op::Finish {
            owner: 2,
            result: None,
        }),
    ];
    let kind = |i| match i {
        1 => Kind::Closure,
        3 => Kind::List,
        _ => Kind::Scalar,
    };
    assert!(image.check_steps(&mut steps, kind));
    let mut calls = 0;
    let mut trace = Vec::new();
    let result = image.run_script(
        &steps,
        1,
        None,
        None,
        |_, request| {
            let RequestKind::Accept(listener) = request else {
                panic!()
            };
            assert_eq!(*listener, 77.into());
            calls += 1;
            Some(Response::Accept(
                slots
                    .iter()
                    .map(|&s| (9.into(), vec![], s.into()))
                    .collect(),
            ))
        },
        |_, value| {
            let Value::Num(n) = value else { panic!() };
            trace.push(u32::try_from(n).unwrap());
            Some(())
        },
    );
    assert!(matches!(result, Some(Exit::Return(Outcome::Value(_)))));
    (calls, trace)
}

#[test]
fn one_prefix_and_one_suspension_with_ordered_independent_resumes() {
    assert_eq!(accept(true, &[3, 5, 2]), (1, vec![77, 3, 77, 5, 77, 2, 77]));
    assert_eq!(accept(true, &[]), (1, vec![77]));
    assert_eq!(accept(true, &[4]), (1, vec![77, 4, 77]));
}

#[test]
fn visible_user_handler_precedes_terminal_accept() {
    assert_eq!(accept(false, &[3, 5, 2]), (0, vec![77]));
}

#[test]
fn duplicate_respond_returns_closed_without_publishing_again() {
    let mut used = false;
    let mut provider = |_, request: RequestKind<'_>| {
        let RequestKind::Respond { slot, payload } = request else {
            panic!()
        };
        assert_eq!(*slot, 3.into());
        assert_eq!(payload, [Value::Num(255.into())]);
        Some(if std::mem::replace(&mut used, true) {
            Response::NetError(4, None)
        } else {
            Response::Respond(Some("written".into()))
        })
    };
    let mut runtime = Runtime::new(&mut provider);
    let mut output = Vec::new();
    let mut choices = Choices::default();
    let packet = pack(
        10,
        vec![
            Slot::scalar(Value::Num(3.into())),
            Slot::List(List::leaf(vec![Value::Num(255.into())])),
        ],
    );
    let mut cells = [packet, Slot::scalar(Value::Bit(false))];
    let op = Op::Perform(send(HostOp::Respond([0, 1, 2, 3, 4, 5, 6]), 0, 1));
    for tag in [0, 4] {
        let next = runtime.execute(
            &op,
            1,
            &[control(op.clone())],
            &mut cells,
            &mut choices,
            &mut |index, value| {
                assert!(index.is_none());
                output.push(value.clone());
                Some(())
            },
        );
        assert_eq!(next, Some(1));
        let Slot::Closure(reply) = &cells[1] else {
            panic!()
        };
        assert_eq!(reply.tag, tag);
        assert!(reply.fields.is_empty());
    }
    assert_eq!(output, [Value::Text("written".into())]);
}

#[test]
fn network_results_follow_the_checked_recipe_and_uncaught_errors_terminate() {
    let tags = [0, 1, 2, 3, 4, 5, 6];
    let mut steps = vec![
        recipe(&[0]),
        recipe(&[2]),
        recipe(&[2]),
        recipe(&[2]),
        recipe(&[]),
        recipe(&[]),
        recipe(&[2]),
    ];
    let mask = |i| Some(Union::atom(if i == 2 { Base::Str } else { Base::Int }));
    let kind = |i| if i == 1 { Kind::Closure } else { Kind::Scalar };
    let listen = send(HostOp::Listen(tags), 0, 1);
    assert!(listen.valid_server(7, &steps, &mask, &kind));
    steps[6] = recipe(&[]);
    assert!(!listen.valid_server(7, &steps, &mask, &kind));
    assert!(failure(tags, Response::NetError(4, Some("bad".into()))).is_none());
    assert!(failure(tags, Response::NetError(6, None)).is_none());

    let mut provider = |_, request: RequestKind<'_>| match request {
        RequestKind::Listen(port) => {
            assert_eq!(*port, 8080.into());
            Some(Response::Listen(11.into()))
        }
        RequestKind::Port(id) => {
            assert_eq!(*id, 11.into());
            Some(Response::Port(8080.into()))
        }
        RequestKind::NetRaise("closed") => None,
        _ => panic!(),
    };
    let mut runtime = Runtime::new(&mut provider);
    let mut cells = [
        Slot::scalar(Value::Num(8080.into())),
        Slot::scalar(Value::Bit(false)),
    ];
    let mut perform = |q, cells: &mut [Slot]| {
        let op = Op::Perform(q);
        runtime.execute(
            &op,
            1,
            &[control(op.clone())],
            cells,
            &mut Choices::default(),
            &mut |_, _| panic!(),
        )
    };
    assert_eq!(perform(listen, &mut cells), Some(1));
    let Slot::Closure(result) = &cells[1] else {
        panic!()
    };
    assert_eq!(result.tag, 0);
    cells[0] = result.fields[0].clone();
    assert_eq!(perform(send(HostOp::Port, 0, 1), &mut cells), Some(1));
    assert_eq!(number(&cells[1]), Some(&8080.into()));
    let mut raise = send(HostOp::NetRaise("closed"), 0, 1);
    raise.payload = None;
    raise.reply = None;
    assert_eq!(perform(raise, &mut cells), None);
}
