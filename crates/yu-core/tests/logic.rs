use std::cell::Cell;
use yu_core::effect::{
    Arm, Instr, Mark, Pattern, Value,
    arm::{Argument, Arms, Error, Rule, Runner, Test},
    logic::{Logic, Search, Split},
};
use yu_core::interval::Term;
use yu_core::recursive::{Action, Arg, Body, Definition, Definitions, Parameter};

fn naturals(n: usize) -> Logic<'static, usize> {
    Logic::delay(move || Split::Yield(n, naturals(n + 1)))
}

fn take<'a, A: 'a>(mut xs: Logic<'a, A>, limit: usize) -> Vec<A> {
    let mut out = Vec::new();
    while out.len() < limit {
        match xs.msplit() {
            Split::Yield(x, tail) => {
                out.push(x);
                xs = tail;
            }
            Split::End => break,
            _ => panic!("unexpected suspension or error"),
        }
    }
    out
}

#[test]
fn infinite_left_and_fair_conjunction() {
    let xs = naturals(0).interleave(Logic::pure(99));
    assert_eq!(take(xs, 5), [0, 99, 1, 2, 3]);
    let xs = naturals(0).fair_bind(|i| naturals(0).bind(move |j| Logic::pure((i, j))));
    let prefix = take(xs, 256);
    for i in 0..=8 {
        assert_eq!(prefix[(1 << i) - 1], (i, 0));
    }
    let xs = naturals(0).bind(|i| naturals(i * 100));
    assert_eq!(take(xs, 4), [0, 1, 2, 3]);
}

#[test]
fn ifte_splits_once_and_commits_to_all_test_answers() {
    let calls = Cell::new(0);
    let xs = Logic::delay(|| {
        calls.set(calls.get() + 1);
        Split::Yield(11, Logic::pure(12))
    });
    let ys = xs.ifte(|x| Logic::pure(x).append(Logic::pure(x)), Logic::pure(99));
    assert_eq!(take(ys, 8), [11, 11, 12, 12]);
    assert_eq!(calls.get(), 1);
    assert!(take(Logic::pure(1).ifte(|_| Logic::empty(), Logic::pure(99)), 1).is_empty());
    assert_eq!(
        take(Logic::empty().ifte(Logic::pure, Logic::pure(99)), 2),
        [99]
    );
}

#[test]
fn failed_rows_are_skipped_iteratively() {
    let xs = naturals(0).fair_bind(|i| {
        if i < 100_000 {
            Logic::empty()
        } else {
            Logic::pure(i)
        }
    });
    assert_eq!(take(xs, 1), [100_000]);
}

fn mark(op: u64) -> Mark {
    Mark {
        parent: 1,
        op,
        weight: vec![0],
    }
}

fn search() -> Search {
    Search::new(mark(0), mark(1)).unwrap()
}

fn choose(left: Instr, right: Instr) -> Instr {
    let arm = |b, body| Arm {
        target: None,
        pattern: Pattern::Bit(b),
        guard: None,
        body,
    };
    Instr::Cases(
        Box::new(Instr::Zero(Box::new(Instr::Send(mark(0), false)))),
        vec![arm(true, left), arm(false, right)],
    )
}

#[test]
fn once_drops_unforced_sibling_and_reject_only_drops_one_branch() {
    let s = search();
    let vm = Runner::plain(64);
    let code = choose(
        Instr::Send(mark(1), true),
        choose(Instr::Lit(Value::Int(8)), Instr::Read(99)),
    );
    let xs = s.start(&code, &vm);
    assert_eq!(take(xs.clone().once(), 2), [Value::Int(8)]);
    let Split::Yield(_, tail) = xs.msplit() else {
        panic!()
    };
    assert!(matches!(tail.msplit(), Split::Stuck));
    assert!(matches!(
        s.start(&code, &Runner::plain(0)).msplit(),
        Split::Timeout
    ));
    assert!(Search::new(mark(0), mark(0)).is_none());
}

#[test]
fn protected_choice_preserves_siblings_across_multiple_answers() {
    let s = search();
    let vm = Runner::plain(64);
    let key = Mark {
        weight: vec![-1],
        ..mark(0)
    };
    let code = choose(Instr::Send(key.clone(), true), Instr::Lit(Value::Int(9)));
    let xs = s.start(&code, &vm).interleave(Logic::pure(Value::Int(4)));
    let Split::Request {
        mark,
        payload: true,
        resume,
    } = xs.msplit()
    else {
        panic!()
    };
    assert_eq!(mark, &key);
    for i in [2, 1, 2] {
        assert_eq!(
            take(resume(i), 5),
            [Value::Int(i), Value::Int(4), Value::Int(9)]
        );
    }
}

#[test]
fn first_two_answers_do_not_enumerate_the_choice_tree() {
    let s = search();
    let vm = Runner::plain(1024);
    let pick = || Instr::Send(mark(0), false);
    let code = (0..99).fold(pick(), |tail, _| {
        Instr::Seq(Box::new(pick()), Box::new(tail))
    });
    // Enumerating all answers would take 2^100 leaves.
    let xs = s.start(&code, &vm);
    assert_eq!(take(xs, 2), [Value::Int(0), Value::Int(1)]);
}

#[test]
fn an_external_effect_in_the_tail_is_not_observed_at_the_head() {
    let s = search();
    let vm = Runner::plain(64);
    let code = choose(Instr::Lit(Value::Int(5)), Instr::Send(mark(3), false));
    let xs = s.start(&code, &vm);
    let Split::Yield(Value::Int(5), tail) = xs.msplit() else {
        panic!()
    };
    let Split::Request { resume, .. } = tail.once().msplit() else {
        panic!()
    };
    assert_eq!(take(resume(11), 2), [Value::Int(11)]);
}

fn defs() -> Definitions {
    Definitions {
        names: vec![7],
        captured: vec![],
        declarations: [(
            7,
            Definition {
                param: Parameter::Plain(Term::Hole(8)),
                body: Body::One(Action::Ret(Arg::Input)),
                extra: vec![],
            },
        )]
        .into(),
    }
}

fn rule() -> Rule {
    Rule {
        mark: mark(2),
        target: 7,
        argument: Argument::Payload,
        test: Test::Boolean,
        yes: 7,
        no: 9,
    }
}

#[test]
fn permissions_and_joint_typing_are_checked_before_execution() {
    assert!(matches!(
        Arms::compile(&defs(), vec![rule()], |_| false),
        Err(Error::Denied(1))
    ));
    let bad = Rule {
        test: Test::Zero,
        ..rule()
    };
    assert!(matches!(
        Arms::compile(&defs(), vec![rule(), bad], |_| true),
        Err(Error::Type(_))
    ));
    let mut shared = defs();
    shared.captured.push(8);
    let other = Rule {
        argument: Argument::Choose(4.into(), 0.into()),
        test: Test::Zero,
        ..rule()
    };
    assert!(matches!(
        Arms::compile(&shared, vec![rule(), other], |_| true),
        Err(Error::Type(_))
    ));
}

#[test]
fn first_arm_is_shallow_and_each_branch_gets_its_own_copy() {
    let s = search();
    let arms = Arms::compile(&defs(), vec![rule(), Rule { yes: 42, ..rule() }], |_| true).unwrap();
    let send = || Instr::Send(mark(2), true);
    let code = choose(Instr::Seq(Box::new(send()), Box::new(send())), send());
    let check = |vm: &Runner<'_>| {
        let xs = s
            .start(&code, vm)
            .ifte(Logic::pure, Logic::pure(Value::Int(44)));
        let Split::Request { resume, .. } = xs.msplit() else {
            panic!()
        };
        assert_eq!(take(resume(13), 3), [Value::Int(13), Value::Int(7)]);
    };
    check(&arms.runner(64, 8));
    #[cfg(feature = "jit")]
    check(&arms.jit(64, 8).unwrap());
    let xs = arms.runner(64, 0);
    assert!(matches!(
        s.start(&code, &xs).once().msplit(),
        Split::Timeout
    ));
}
