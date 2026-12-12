use yu_core::effect::{
    Arm, Instr, Mark, Outcome, Pattern, Value,
    call::{Call, Creation, Factory, Permission, ResultStep, Rule},
    infer::{Error, Point},
};

fn mark(op: u64) -> Mark {
    Mark {
        parent: 1,
        op,
        weight: vec![0],
    }
}
fn send(op: u64) -> Instr {
    Instr::Send(mark(op), true)
}
fn seq(x: Instr, y: Instr) -> Instr {
    Instr::Seq(Box::new(x), Box::new(y))
}

fn escape(action: Instr) -> Factory {
    Factory {
        action,
        permit: Permission::Only(vec![1]),
        rules: vec![Rule {
            target: mark(0),
            literal: None,
            body: Instr::ResumeVar(0, 0),
        }],
        normal: Instr::Read(1),
    }
}

#[test]
fn multiple_calls_reuse_the_original_unwrapped_continuation() {
    let action = Instr::Tag("reply".into(), Box::new(send(0)));
    let f = escape(action)
        .compile([Point::Int(())].into(), &|_, _| false)
        .unwrap();
    assert!(f.immediate().is_empty());
    assert_eq!(f.latent().row, [mark(0)].into());
    let Creation::Ready(k) = f.create(16) else {
        panic!()
    };
    for i in [0, 5, 0, u64::MAX] {
        let Outcome::Returned(Value::Tag(t, x)) = k.call(Value::Int(i), 16) else {
            panic!()
        };
        assert_eq!(&*t, "reply");
        assert_eq!(*x, Value::Int(i));
    }
    assert!(matches!(k.call(Value::Bit(true), 16), Outcome::Stuck));
}

#[test]
fn forwarding_preserves_the_handler_until_a_match_then_removes_it() {
    let protected = Mark {
        weight: vec![-1],
        ..mark(0)
    };
    let action = seq(Instr::Send(protected.clone(), false), seq(send(0), send(0)));
    let f = escape(action)
        .compile([Point::Int(())].into(), &|_, _| true)
        .unwrap();
    assert_eq!(f.immediate(), &[protected.clone()].into());
    let Creation::Forward(q) = f.create(32) else {
        panic!()
    };
    assert_eq!(q.mark(), &protected);
    for i in [0, 7] {
        let Creation::Ready(c) = q.resume(i, 32) else {
            panic!()
        };
        let Outcome::Suspended(r) = c.call(Value::Int(3), 32) else {
            panic!()
        };
        assert_eq!(r.mark, &mark(0));
        assert!(matches!(r.resume(i,32),Outcome::Returned(Value::Int(x)) if x==i));
    }
}

#[test]
fn argument_and_body_suspensions_keep_the_right_stack() {
    let call = Call {
        functions: vec![
            escape(seq(send(1), send(0))),
            escape(seq(send(2), seq(send(0), send(4)))),
        ],
        argument: send(3),
    };
    let p = call.compile(&|_, _| false).unwrap();
    assert!(matches!(p.run(0), ResultStep::Timeout));
    let mut step = p.run(64);
    for op in 1..=4 {
        let ResultStep::Suspended(q) = step else {
            panic!()
        };
        assert_eq!(q.mark(), &mark(op));
        step = q.resume(op, 64);
        if op == 4 {
            assert!(matches!(
                q.resume(99, 64),
                ResultStep::Returned(Value::Int(99))
            ));
        }
    }
    assert!(matches!(step, ResultStep::Returned(Value::Int(4))));
}

#[test]
fn caller_constraints_and_nested_permissions_are_checked_before_execution() {
    let call = Call {
        functions: vec![escape(send(0))],
        argument: Instr::Lit(Value::Bit(false)),
    };
    assert!(matches!(
        call.compile(&|_, _| true),
        Err(Error::ExpectedInteger)
    ));
    let arm = Arm {
        target: Some(mark(0)),
        pattern: Pattern::Bind,
        body: Instr::Resume(0, 5),
        guard: None,
    };
    let x = Instr::Install(Box::new(send(0)), vec![arm], vec![]);
    assert_eq!(x.infer(&|_, _| false), Err(Error::Denied(1)));
    assert_eq!(x.infer(&|_, p| p == 1).unwrap().row, [mark(0)].into());
}

#[test]
fn rows_do_not_lose_a_guarded_or_partial_request() {
    let arm = |pattern, guard| Arm {
        target: Some(mark(0)),
        pattern,
        body: Instr::Lit(Value::Int(5)),
        guard,
    };
    let x = Instr::Install(
        Box::new(send(0)),
        vec![
            arm(Pattern::Bind, Some(Instr::Zero(Box::new(send(1))))),
            arm(Pattern::Bit(true), None),
            arm(Pattern::Bit(false), None),
        ],
        vec![],
    );
    assert_eq!(
        x.infer(&|_, _| true).unwrap().row,
        [mark(0), mark(1)].into()
    );
}

#[test]
fn a_surviving_tag_keeps_its_whole_payload_for_typing() {
    let t = Instr::Tag("flag".into(), Box::new(Instr::Lit(Value::Bit(false))));
    let make = |pat, body| Arm {
        target: None,
        pattern: Pattern::Tag("flag".into(), Box::new(pat)),
        body,
        guard: None,
    };
    let x = Instr::Cases(
        Box::new(t),
        vec![
            make(Pattern::Bit(true), Instr::Lit(Value::Int(0))),
            make(Pattern::Bind, Instr::Read(0)),
        ],
    );
    assert_eq!(
        x.infer(&|_, _| true).unwrap().values,
        [Point::Int(()), Point::Bit(false), Point::Bit(true)].into()
    );
}

#[test]
fn deep_strict_calls_use_the_explicit_stack() {
    let functions = (0..20000)
        .map(|_| Factory {
            action: Instr::Lit(Value::Int(0)),
            permit: Permission::Hidden,
            rules: vec![],
            normal: Instr::Read(0),
        })
        .collect();
    let p = Call {
        functions,
        argument: Instr::Lit(Value::Int(8)),
    }
    .compile(&|_, _| false)
    .unwrap();
    assert!(matches!(p.run(2), ResultStep::Returned(Value::Int(8))));
}
