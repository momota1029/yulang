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
";

fn compile(src: &str) -> Program {
    Prelude::standard()
        .unwrap()
        .compile_program(src.into())
        .unwrap()
}

fn reject(src: &str, expected: Cause) {
    let err = Prelude::standard()
        .unwrap()
        .compile_program(src.into())
        .unwrap_err();
    assert_eq!(err.cause, expected, "{src}");
    assert!(!src[err.range].trim().is_empty());
}

fn check(p: &Program, expected: Outcome) {
    let encoded = serde_json::to_vec(p.image()).unwrap();
    let loaded = serde_json::from_slice::<Image>(&encoded)
        .unwrap()
        .link()
        .unwrap();
    let result = Some(Exit::Return(expected));
    assert_eq!(p.run(0, Value::Bit(false), 12), result);
    assert_eq!(loaded.run(0, Value::Bit(false), 12), result);
}

fn num(n: u64) -> Outcome {
    Outcome::Value(Value::Num(n.into()))
}

#[test]
fn a_long_request_sequence_reloads_at_the_default_json_depth() {
    let requests = vec!["ask::choose true"; 80].join("; ");
    let p = compile(&format!("{ASK}{{{requests}}}.run.finish"));
    check(&p, num(8));
}

#[test]
fn resumption_consumes_the_inner_handler_and_unmatched_payloads_pass_through() {
    for (expr, n) in [
        ("(ask::choose true).run.finish", 7),
        ("ask::finish(ask::run (ask::choose true))", 7),
        ("(ask::choose(false)).run.finish", 8),
        ("{ask::choose true; ask::choose true}.run.finish", 8),
    ] {
        let src = format!("{ASK}my f n = if n == 0: ({expr}) else: f (n - 1)\nf 3");
        let program = compile(&src);
        assert_eq!(
            program.image().entry(0, Base::Bool).unwrap().returns,
            Union::atom(Base::Int)
        );
        check(&program, num(n));
        let capped = Prelude::standard()
            .unwrap()
            .compile_program_with_fuel(src.into(), 1)
            .unwrap();
        check(&capped, Outcome::Timeout);
    }
    reject(
        &format!("{ASK}(ask::choose true).run"),
        Cause::Unhandled(Mark {
            parent: 0,
            op: 0,
            weight: vec![],
        }),
    );
    reject(
        &format!("{ASK}(ask::choose true).finish.run"),
        Cause::Unknown("run".into()),
    );
}

#[test]
fn same_act_has_one_candidate_and_distinct_acts_compete_independently_of_order() {
    let a = "act a:
    pub first: bool -> int
    pub second: bool -> int
    pub take(x: [a] _) = catch x:
        first b, _ -> 1
        second b, _ -> 2
";
    let b = "act b:
    our first: bool -> int
    our take(x: [b] _) = catch x:
        first b, _ -> 3
";
    for acts in [format!("{a}{b}"), format!("{b}{a}")] {
        check(
            &compile(&format!(
                "{acts}(if false: a::first true else: a::second false).take"
            )),
            num(2),
        );
        let both = "(if false: a::first true else: b::first true)";
        reject(
            &format!("{acts}{both}.take"),
            Cause::Ambiguous("take".into()),
        );
        check(&compile(&format!("{acts}(a::take {both}).take")), num(3));
    }
}

#[test]
fn arm_effects_determine_the_next_dot_and_can_change_the_result_union() {
    let relay = "act relay:
    our next(x: [relay] _) = catch x:
        fire b, _ -> ask::choose false
    our fire: bool -> int
    our bit(x: [relay] _) = catch x:
        fire b, _ -> b
";
    let src = format!("{relay}{ASK}my id n = n\nid ((relay::fire true).next.run.finish)");
    check(&compile(&src), num(8));
    let p = compile(&format!(
        "{relay}{ASK}my id n = n\nid ((relay::fire true).bit)"
    ));
    assert_eq!(
        p.image().entry(0, Base::Bool).unwrap().returns,
        Union::atom(Base::Bool).join(Union::atom(Base::Int))
    );
    check(&p, Outcome::Value(Value::Bit(true)));
    reject(
        &format!("{relay}{ASK}((relay::fire true).bit) + 1"),
        Cause::Branch(Error::Inconsistent),
    );
}

#[test]
fn declarations_check_permission_and_replies_even_when_unused() {
    let extra = "act other:
    our op: bool -> int
";
    reject(
        &format!("{extra}{}0", ASK.replace("[ask]", "[other]")),
        Cause::InvalidHandler,
    );
    reject(
        &format!("{}0", ASK.replace("[ask] ", "")),
        Cause::InvalidHandler,
    );
    reject(
        &format!("{}0", ASK.replace("k(7)", "k(false)")),
        Cause::InconsistentTypes,
    );
    reject(
        &format!("{ASK}    our finish: bool -> int\n0"),
        Cause::Duplicate("finish".into()),
    );
    reject(
        &format!("{ASK}(ask::choose 1).finish"),
        Cause::InconsistentTypes,
    );
    reject(
        &format!("{ASK}(ask::choose true).other"),
        Cause::Unknown("other".into()),
    );
}
