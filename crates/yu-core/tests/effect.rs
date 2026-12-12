use Instr::{Install, Lit, Read, Resume, Send, Seq, Tag, Zero};
use yu_core::effect::{Arm, Instr, Mark, Outcome, Pattern, Value};

fn mark(op: u64) -> Mark {
    Mark {
        parent: 0,
        op,
        weight: vec![0, -2],
    }
}

fn op(k: u64, body: Instr) -> Arm {
    Arm {
        target: Some(mark(k)),
        pattern: Pattern::Bind,
        body,
        guard: None,
    }
}

fn bind(x: Instr, y: Instr) -> Instr {
    Seq(Box::new(x), Box::new(y))
}
fn handle(x: Instr, arms: Vec<Arm>) -> Instr {
    Install(Box::new(x), arms, vec![])
}
fn int(x: u64) -> Instr {
    Lit(Value::Int(x))
}

fn returns(out: Outcome<'_>, expected: Value) {
    let Outcome::Returned(v) = out else {
        panic!("{out:?}")
    };
    assert_eq!(v, expected);
}

#[test]
fn same_key_from_protected_callback_skips_even_a_suspending_guard() {
    let mut inner = op(1, int(99));
    inner.target.as_mut().unwrap().weight[0] = 1;
    inner.guard = Some(Zero(Box::new(Send(mark(2), true))));
    let e = handle(
        handle(Send(mark(1), true), vec![inner]),
        vec![op(1, Resume(0, 7))],
    );
    returns(e.run(100), Value::Int(7));
}

#[test]
fn a_hit_omits_the_handler_but_a_forwarded_request_keeps_it() {
    let action = bind(Send(mark(1), false), Send(mark(1), true));
    let mut only_true = op(1, int(42));
    only_true.pattern = Pattern::Bit(true);
    let e = handle(handle(action, vec![only_true]), vec![op(1, Resume(0, 1))]);
    returns(e.run(100), Value::Int(42));

    let e = handle(
        bind(Send(mark(1), true), Send(mark(1), false)),
        vec![op(1, Resume(0, 7))],
    );
    let Outcome::Suspended(q) = e.run(100) else {
        panic!("second operation should escape")
    };
    assert!(!q.payload);
    returns(q.resume(9, 20), Value::Int(9));
}

#[test]
fn repeated_resume_of_a_guard_can_choose_the_arm_or_forward_the_original_request() {
    let mut a = op(1, int(99));
    a.guard = Some(Zero(Box::new(Send(mark(2), true))));
    let e = handle(
        handle(Send(mark(1), false), vec![a]),
        vec![op(1, Resume(0, 5))],
    );
    let Outcome::Suspended(q) = e.run(100) else {
        panic!("guard")
    };
    assert_eq!(q.mark, &mark(2));
    returns(q.resume(1, 100), Value::Int(5));
    returns(q.resume(0, 100), Value::Int(99));
    returns(q.resume(1, 100), Value::Int(5));
}

#[test]
fn reentrant_capture_preserves_the_caller_below_the_shared_prefix() {
    // Reply to A, suspend at B during the first invocation of k.
    // Returning from B starts k a second time, with a different reply.
    let action = bind(Send(mark(1), false), bind(Send(mark(2), true), Read(1)));
    let e = handle(action, vec![op(1, bind(Resume(0, 3), Resume(0, 7)))]);
    let Outcome::Suspended(first) = e.run(100) else {
        panic!("first B")
    };
    assert_eq!(first.mark, &mark(2));
    assert_eq!(first.windows(), 2);
    for v in [2, 4] {
        let Outcome::Suspended(second) = first.resume(v, 100) else {
            panic!("second B")
        };
        assert_eq!(second.mark, &mark(2));
        returns(second.resume(1, 100), Value::Int(7));
        returns(second.resume(0, 100), Value::Int(7));
    }
}

#[test]
fn normal_return_arms_run_on_miss_and_are_absent_on_shallow_resumption() {
    let key = mark(3);
    let e = Install(
        Box::new(Send(key, true)),
        vec![op(1, int(4))],
        vec![Arm {
            target: None,
            pattern: Pattern::Bind,
            body: Tag("done".into(), Box::new(Read(0))),
            guard: None,
        }],
    );
    let Outcome::Suspended(q) = e.run(100) else {
        panic!("miss")
    };
    returns(
        q.resume(2, 100),
        Value::Tag("done".into(), Value::Int(2).into()),
    );
    let e = Install(
        Box::new(Send(mark(1), true)),
        vec![op(1, Resume(0, 7))],
        vec![Arm {
            target: None,
            pattern: Pattern::Bind,
            body: int(4),
            guard: None,
        }],
    );
    returns(e.run(100), Value::Int(7));
}

#[test]
fn skipping_a_whole_array_still_counts_every_abstract_step() {
    let n = 256;
    let mut e = Send(mark(1), true);
    for _ in 0..n {
        e = bind(e, Read(0));
    }
    assert!(matches!(e.run(2 * n + 1), Outcome::Timeout));
    let Outcome::Suspended(q) = e.run(2 * n + 2) else {
        panic!("must suspend")
    };
    assert_eq!(q.windows(), 1);
    assert!(matches!(q.resume(3, 2 * n), Outcome::Timeout));
    returns(q.resume(3, 2 * n + 1), Value::Int(3));
    returns(q.resume(10, 2 * n + 1), Value::Int(10));
}
