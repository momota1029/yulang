#![cfg(feature = "syntax")]

use yu_core::{
    effect::nominal::{
        Error as Nominal,
        syntax::{Cause, Diagnostic, Prelude},
    },
    fatal::Exit,
    interval::Base,
    recursive::branch::{Error, Image, Outcome, Program, Value},
};

fn compile(src: &str) -> Program {
    Prelude::standard()
        .unwrap()
        .compile_program(src.into())
        .unwrap()
}

fn reject(src: &str) -> Diagnostic {
    let d = Prelude::standard()
        .unwrap()
        .compile_program(src.into())
        .unwrap_err();
    assert!(!src[d.range.clone()].trim().is_empty());
    d
}

fn check(p: &Program, ty: &str, expected: Exit<Outcome>) {
    let entry = p.image().entry(0, Base::Bool).unwrap();
    assert_eq!(entry.returns.to_string(), ty);
    let wire = serde_json::to_vec(p.image()).unwrap();
    let image: Image = serde_json::from_slice(&wire).unwrap();
    let vm = image.link().unwrap();
    let first = p.run(0, Value::Bit(false), 4096);
    assert_eq!(vm.run(0, Value::Bit(false), 4096), first);
    assert_eq!(first, Some(expected));
}

fn value(v: Value) -> Exit<Outcome> {
    Exit::Return(Outcome::Value(v))
}

#[test]
fn one_arm_table_has_independent_parameters_at_every_call() {
    let p = compile(
        "my get v = case v: nil -> builtin::abort \"missing\", just x -> x
my tmp = get (just \"x\")
if get (just true): tmp else: get (just 1)",
    );
    check(&p, "int | str", value(Value::Text("x".into())));
    // Each call emits one operand even though it checks both arms.
    let entry = p.image().entry(0, Base::Bool).unwrap();
    assert_eq!(entry.calls.len(), 3);
    assert_eq!(
        entry
            .calls
            .iter()
            .copied()
            .collect::<std::collections::HashSet<_>>()
            .len(),
        3
    );
}

#[test]
fn an_absent_constructor_constrains_its_shared_parameter() {
    let source = "enum pair 'a = left 'a | right 'a
use pair::*
my pick v = case v: left n -> n + 1, right s -> s
pick (right \"x\")";
    assert_eq!(reject(source).cause, Cause::Branch(Error::Inconsistent));
    let independent = source.replace("pair 'a = left 'a", "pair 'a 'b = left 'b");
    check(
        &compile(&independent),
        "int | str",
        value(Value::Text("x".into())),
    );
}

#[test]
fn arms_affect_the_result_even_when_shadowed_or_absent() {
    let p = compile("case nil: nil -> 7, nil -> false, just x -> x");
    check(&p, "int | bool", value(Value::Num(7.into())));
    assert_eq!(p.image().entry(0, Base::Bool).unwrap().calls.len(), 1);
    for src in [
        "(case nil: nil -> 1, just x -> true) + 1",
        "case just \"x\": just a -> a, just y -> y + 1, nil -> 0",
        "my unused v = case v: just n -> n, nil -> false + 1\n0",
    ] {
        assert_eq!(reject(src).cause, Cause::Branch(Error::Inconsistent));
    }
}

#[test]
fn no_speculative_execution_of_payloads_or_arms() {
    let p = compile(
        "my take v = case v: nil -> builtin::abort \"empty\", just a -> a
take (if true: just \"kept\" else: just (builtin::abort \"bad\"))",
    );
    check(&p, "str", value(Value::Text("kept".into())));
    let p = compile(
        "case just (builtin::abort \"first\"): just _ -> builtin::abort \"second\", nil -> 0",
    );
    check(&p, "int", Exit::Abort("first".into()));
    let p = compile("case nil: nil -> builtin::abort \"missing\", just x -> x");
    check(&p, "never", Exit::Abort("missing".into()));
}

#[test]
fn call_through_a_case_arm_can_join_a_recursive_component() {
    let p = compile(
        "my again m = case m: nil -> 0, just x -> step x
my step x = again (if x == 0: nil else: just (x - 1))
again (just 1000)",
    );
    check(&p, "int", value(Value::Num(0.into())));
    assert_eq!(
        p.run(0, Value::Bit(false), 10),
        Some(Exit::Return(Outcome::Timeout))
    );
    assert!(p.image().entry(3, Base::Str).is_none());
}

#[test]
fn nested_cases_reserve_distinct_arm_numbers_and_use_the_current_argument() {
    let p = compile(
        "my first b = case (if b: just 3 else: nil):
    just x -> (case ok x: ok y -> y, err _ -> false)
    nil -> 0
first true",
    );
    check(&p, "int | bool", value(Value::Num(3.into())));
    let p = compile(
        "my a = extract (just 4)
my extract v = case v: nil -> 0, just x -> x
extract (just a)",
    );
    check(&p, "int", value(Value::Num(4.into())));
}

#[test]
fn handled_calls_and_methods_work_inside_enum_arguments_and_arms() {
    let p = compile(
        "act ask:
    our choose: bool -> int
    our finish(x: [ask] _) = catch x:
        choose b, _ -> 8
my fire b = ask::choose b
my get v = case v: nil -> 0, just n -> n + ((fire false).finish)
get (just ((fire true).finish))",
    );
    check(&p, "int", value(Value::Num(16.into())));
}

#[test]
fn nominal_coverage_and_arity_checked_before_scalar_inference() {
    let d = reject("my unused m = case m: just x -> x\n0");
    assert!(matches!(d.cause, Cause::Type(Nominal::Missing(_))));
    assert_eq!(d.constructor.as_deref(), Some("opt::nil"));
    for src in [
        "case ok 1: nil -> 0, just x -> x",
        "case just 1: just x -> x, err y -> y",
        "case (if true: nil else: ok 1): nil -> 0, just x -> x",
    ] {
        assert_eq!(reject(src).cause, Cause::WrongEnum);
    }
    for src in [
        "case just: nil -> 0, just x -> x",
        "case nil: nil -> 0, just -> 1",
    ] {
        assert_eq!(reject(src).cause, Cause::Arity);
    }
}

#[test]
fn captures_do_not_fall_back_to_an_outer_function_or_constant() {
    for src in [
        "my n = 3\nmy f n = case nil: nil -> n, just y -> y\nf 7",
        "my x = 3\nmy f x = case x: nil -> x, just y -> y\nf nil",
    ] {
        assert!(matches!(reject(src).cause, Cause::Unsupported(_)));
    }
}
