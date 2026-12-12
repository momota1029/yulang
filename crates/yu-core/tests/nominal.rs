use yu_core::effect::{
    Instr, Mark, Value,
    infer::{Error as TypeError, Point},
    nominal::{Arm, Body, Decl, Error, Key, ResultStep, Source, Subject},
};

const NIL: Key = Key { owner: 1, tag: 0 };
const JUST: Key = Key { owner: 1, tag: 1 };

fn opt(subject: Subject) -> Source {
    Source {
        decl: Decl {
            owner: 1,
            arity: 1,
            layout: vec![None, Some(0)],
        },
        subject,
        rows: vec![
            Arm {
                key: NIL,
                body: Body::Ignore(Instr::Lit(Value::Int(0))),
            },
            Arm {
                key: JUST,
                body: Body::Read(Instr::Read(0)),
            },
        ],
    }
}

fn number(i: u64) -> Subject {
    Subject::Data(JUST, Instr::Lit(Value::Int(i)))
}

fn mark() -> Mark {
    Mark {
        parent: 2,
        op: 1,
        weight: vec![0],
    }
}

#[test]
fn coverage_and_identity_come_from_the_declaration() {
    let mut missing = opt(number(42));
    missing.rows.remove(0);
    assert_eq!(
        missing.compile(&|_, _| false).err(),
        Some(Error::Missing(NIL))
    );
    let foreign = Key { owner: 2, tag: 0 };
    assert_eq!(
        opt(Subject::Null(foreign)).compile(&|_, _| false).err(),
        Some(Error::Unknown(foreign))
    );
    assert_eq!(
        opt(Subject::Null(JUST)).compile(&|_, _| false).err(),
        Some(Error::Arity(JUST))
    );
}

#[test]
fn first_arm_wins_but_shadowed_arms_still_typecheck() {
    let mut x = opt(number(42));
    x.rows.push(Arm {
        key: JUST,
        body: Body::Read(Instr::Read(1)),
    });
    assert_eq!(
        x.compile(&|_, _| false).err(),
        Some(Error::Term(TypeError::Unbound(1)))
    );
    let mut y = opt(number(42));
    y.rows.push(Arm {
        key: JUST,
        body: Body::Ignore(Instr::Lit(Value::Bit(true))),
    });
    let p = y.compile(&|_, _| false).unwrap();
    assert!(p.summary().values.contains(&Point::Bit(false)));
    assert!(matches!(p.run(8), ResultStep::Returned(Value::Int(42))));
}

#[test]
fn ignored_payload_is_strict_and_replay_does_not_restart_the_scrutinee() {
    let mut x = opt(Subject::Data(JUST, Instr::Send(mark(), true)));
    x.rows[1].body = Body::Ignore(Instr::Lit(Value::Int(77)));
    let p = x.compile(&|_, _| false).unwrap();
    assert!(matches!(p.run(0), ResultStep::Timeout));
    let ResultStep::Suspended(q) = p.run(8) else {
        panic!()
    };
    assert_eq!(q.mark(), &mark());
    for reply in [4, 5] {
        assert!(matches!(
            q.resume(reply, 8),
            ResultStep::Returned(Value::Int(77))
        ));
    }
}

#[test]
fn long_case_uses_explicit_pending_branches_and_forward_jumps() {
    let mut subject = number(42);
    for _ in 0..10000 {
        subject = Subject::Branch(
            Instr::Lit(Value::Bit(false)),
            Box::new(number(1)),
            Box::new(subject),
        );
    }
    let p = opt(subject).compile(&|_, _| false).unwrap();
    assert!(matches!(p.run(2), ResultStep::Returned(Value::Int(42))));
}
