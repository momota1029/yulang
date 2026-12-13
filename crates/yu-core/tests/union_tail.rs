#![cfg(feature = "syntax")]
use yu_core::{
    effect::{
        Mark,
        nominal::syntax::{Cause, Prelude},
    },
    fatal::Exit,
    interval::Base,
    recursive::branch::{Error, Image, Outcome, Program, Union, Value},
};

const ASK: &str = "act ask:
    our run(x: [ask] _) = catch x:
        ask::choose true, k -> k(7)
        v -> v
    our finish(x: [_] _) = catch x:
        choose b, _ -> 8
    our choose: bool -> int
    our flag(x: [ask] _) = catch x:
        choose b, _ -> b
";
const LOOP: &str = "my left n = if n == 0: request true else: right (n - 1)
my right n = if n == 0: ({ask::choose true; ask::choose true}) else: left (n - 1)
my request b = ask::choose b
";

fn compile(src: &str) -> Program {
    Prelude::standard()
        .unwrap()
        .compile_program(src.into())
        .unwrap()
}

fn rejected(src: &str, cause: Cause) {
    let err = Prelude::standard()
        .unwrap()
        .compile_program(src.into())
        .unwrap_err();
    assert_eq!(err.cause, cause, "{src}");
    assert!(!src[err.range].trim().is_empty());
}

fn check(p: &Program, depth: usize, value: Outcome) {
    let wire = serde_json::to_vec(p.image()).unwrap();
    let load = serde_json::from_slice::<Image>(&wire)
        .unwrap()
        .link()
        .unwrap();
    let expect = Some(Exit::Return(value));
    assert_eq!(p.run(0, Value::Bit(false), depth), expect);
    assert_eq!(load.run(0, Value::Bit(false), depth), expect);
}

fn number(i: u64) -> Outcome {
    Outcome::Value(Value::Num(i.into()))
}

#[test]
fn caller_handles_a_mutual_cycle_once_including_the_forwarded_continuation() {
    for n in [0, 1, 2, 3, 2000] {
        let p = compile(&format!("{ASK}{LOOP}(left {n}).run.finish"));
        check(&p, n + 3, number(if n % 2 == 0 { 7 } else { 8 }));
        let max_depth = if n % 2 == 0 { n + 3 } else { n + 2 };
        check(&p, max_depth - 1, Outcome::Timeout);
        assert_eq!(p.signature(3).unwrap().upper, Union::atom(Base::Bool));
        assert_eq!(p.signature(1).unwrap().upper, Union::atom(Base::Int));
    }
    let s = format!("{ASK}{LOOP}ask::finish(ask::run(left 2))");
    check(&compile(&s), 5, number(7));
    let limited = Prelude::standard()
        .unwrap()
        .compile_program_with_fuel(s.into(), 1)
        .unwrap();
    check(&limited, 5, Outcome::Timeout);
}

#[test]
fn contexts_share_equal_calls_and_separate_different_handlers() {
    let a = "my ask_for b = ask::choose b\n";
    let p = compile(&format!(
        "{ASK}{a}((ask_for true).run.finish) + ((ask_for false).run.finish)"
    ));
    check(&p, 2, number(15));
    assert!(p.signature(2).is_none());
    let p = compile(&format!(
        "{ASK}{a}((ask_for true).run.finish) + ((ask_for true).finish)"
    ));
    check(&p, 2, number(15));
    assert!(p.signature(2).is_some());
    let p = compile(&format!("{ASK}{a}my id x = x\nid ((ask_for false).flag)"));
    assert_eq!(
        p.signature(0).unwrap().lower,
        Union::atom(Base::Bool).join(Union::atom(Base::Int))
    );
    check(&p, 3, Outcome::Value(Value::Bit(false)));
}

#[test]
fn lookup_uses_all_reachable_exits_before_specializing_even_an_untaken_branch() {
    let other = "act other:
    our pick: bool -> int
    our finish(x: [other] _) = catch x:
        pick b, _ -> 9
";
    let left = "my left b = if b: ask::choose true else: right true\n";
    let right = "my right b = if b: other::pick false else: left true\n";
    for defs in [format!("{left}{right}"), format!("{right}{left}")] {
        let src = format!("{ASK}{other}{defs}");
        rejected(
            &format!("{src}(left true).finish"),
            Cause::Ambiguous("finish".into()),
        );
        check(
            &compile(&format!("{src}(ask::finish(left false)).finish")),
            4,
            number(9),
        );
        check(
            &compile(&format!("{src}(ask::finish(left true)).finish")),
            3,
            number(8),
        );
    }
}

#[test]
fn no_candidate_from_caller_itself_or_already_handled_requests() {
    let src = format!("{ASK}my pass n = if n == 0: ask::choose true else: pass (n - 1)\n");
    let unhandled = Cause::Unhandled(Mark {
        parent: 0,
        op: 0,
        weight: vec![],
    });
    rejected(&format!("{src}(pass 0).run"), unhandled);
    rejected(
        &format!("{src}(pass 0).finish.run"),
        Cause::Unknown("run".into()),
    );
    rejected(
        &format!("{src}(pass true).finish"),
        Cause::Branch(Error::Inconsistent),
    );
    rejected(
        &format!("{ASK}my f b = ask::choose b\n(f 0).finish"),
        Cause::Branch(Error::Inconsistent),
    );
    rejected(
        &format!("{ASK}my f b = ask::choose b\nf true"),
        Cause::Unhandled(Mark {
            parent: 0,
            op: 0,
            weight: vec![],
        }),
    );
}

#[test]
fn partial_handler_leaves_a_row_for_the_callers_handler() {
    let local = format!("{ASK}my f b = (ask::choose b).run\n");
    check(&compile(&format!("{local}(f true).finish")), 2, number(7));
    check(&compile(&format!("{local}(f false).finish")), 2, number(8));
    let forward = format!(
        "{ASK}    our pass(x: [ask] _) = catch x:
        choose b, _ -> other::pick true
act other:
    our pick: bool -> int
    our finish(x: [other] _) = catch x:
        pick b, _ -> 9
my f b = (ask::choose b).pass
"
    );
    check(&compile(&format!("{forward}(f true).finish")), 2, number(9));
    rejected(
        &format!("{forward}(f true).run"),
        Cause::Unknown("run".into()),
    );
}

#[test]
fn pure_return_uses_the_value_arm_and_payloads_can_be_computed() {
    let src = format!(
        "{ASK}    our answer(x: [ask] _) = catch x:
        choose b, _ -> 9
        v -> 10
my fire n = if n == 0: ask::choose (n == 0) else: 3
"
    );
    check(&compile(&format!("{src}(fire 0).answer")), 2, number(9));
    check(&compile(&format!("{src}(fire 1).answer")), 2, number(10));
    check(&compile(&format!("{src}(fire 0).run.finish")), 2, number(7));
}
