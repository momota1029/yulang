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

#[test]
fn resume_runs_the_callers_test_and_discard_skips_it() {
    let defs = format!("{ASK}{LOOP}my check n = (left n) == 0\n");
    for n in [0, 2, 2000] {
        let p = compile(&format!("{defs}(check {n}).run.finish"));
        assert_eq!(
            p.signature(0).unwrap().lower,
            Union::atom(Base::Bool).join(Union::atom(Base::Int))
        );
        check(&p, n + 4, Outcome::Value(Value::Bit(false)));
        check(&p, n + 3, Outcome::Timeout);
    }
    check(
        &compile(&format!("{defs}(check 1).run.finish")),
        4,
        number(8),
    );
    let no = defs.replace("request true", "request false");
    check(&compile(&format!("{no}(check 2).run.finish")), 6, number(8));
    let zero = defs.replace("k(7)", "k(0)");
    check(
        &compile(&format!("{zero}(check 0).run.finish")),
        4,
        Outcome::Value(Value::Bit(true)),
    );
}

#[test]
fn compose_frames_inside_out_across_multiple_functions() {
    let src = format!(
        "{ASK}{LOOP}my check n = 0 == (left n)
my wrap n = if check n: 22 else: 33
(wrap 2).run.finish"
    );
    check(&compile(&src), 7, number(33));
    check(&compile(&src.replace("k(7)", "k(0)")), 7, number(22));
    check(
        &compile(&src.replace("request true", "request false")),
        7,
        number(8),
    );
    let new_request =
        format!("{ASK}{LOOP}my wrap n = {{left n; ask::choose true}}\n(wrap 2).run.finish");
    check(&compile(&new_request), 6, number(8));
}

#[test]
fn method_candidates_include_requests_from_the_continuation() {
    let src = format!(
        "{ASK}act other:
    our pick: bool -> int
    our finish(x: [other] _) = catch x:
        pick b, _ -> 9
{LOOP}my wrap n = if (left n) == 0: 17 else: other::pick true
"
    );
    rejected(
        &format!("{src}(wrap 2).finish"),
        Cause::Ambiguous("finish".into()),
    );
    let selected = format!("{src}(ask::finish((wrap 2).run)).finish");
    check(&compile(&selected), 6, number(9));
    check(&compile(&selected.replace("k(7)", "k(0)")), 6, number(17));
    check(
        &compile(&selected.replace("request true", "request false")),
        6,
        number(8),
    );
}

#[test]
fn only_distinct_continuations_duplicate_the_same_callee() {
    let defs = format!("{ASK}my send b = ask::choose b\n");
    let one = compile(&format!(
        "{defs}my f b = if b: (send true) == 0 else: (send false) == 0\n(f true).run.finish"
    ));
    assert!(one.signature(3).is_none());
    check(&one, 3, Outcome::Value(Value::Bit(false)));
    for b in [true, false] {
        let p = compile(&format!(
            "{defs}my f b = if b: (send true) == 0 else: send true\n(f {b}).run.finish"
        ));
        assert!(p.signature(3).is_some());
        assert!(p.signature(4).is_none());
        check(
            &p,
            3,
            if b {
                Outcome::Value(Value::Bit(false))
            } else {
                number(7)
            },
        );
    }
}

#[test]
fn growing_continuation_in_scc_is_unsupported_even_on_an_untaken_branch() {
    for back in ["my g n = f n\n", "my g n = h n\nmy h n = f n\n"] {
        let src = format!(
            "{ASK}my f n = if n == 0: ask::choose true else: ({{g (n - 1); ask::choose false}})\n{back}(f 0).run.finish"
        );
        let err = Prelude::standard()
            .unwrap()
            .compile_program(src.as_str().into())
            .unwrap_err();
        assert!(matches!(err.cause, Cause::Unsupported(_)), "{err:?}");
        assert!(src[err.range].contains("g (n - 1)"));
    }
}
