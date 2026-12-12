#![cfg(feature = "syntax")]

use yu_core::effect::{
    Value,
    infer::Point,
    nominal::{
        Error, ResultStep,
        syntax::{Cause, Prelude, compile},
    },
};

fn eval(text: &str) -> Value {
    let c = compile(text.into()).unwrap();
    assert!(c.unreachable.is_empty());
    let ResultStep::Returned(v) = c.program.run(32) else {
        panic!("expected value")
    };
    assert!(c.program.summary().values.contains(&v.point()));
    v
}

fn rejected(text: &str) -> Cause {
    let err = compile(text.into()).err().expect("must not lower");
    assert!(text.get(err.range).is_some());
    err.cause
}

#[test]
fn explicit_opt_and_prelude_go_through_the_same_checker() {
    let text = "enum opt 'a = nil | just 'a\ncase just 42: nil -> 0, just x -> x";
    assert_eq!(eval(text), Value::Int(42));
    assert_eq!(eval("case nil: just x -> x, nil -> 0"), Value::Int(0));
    assert_eq!(
        eval("case just(7): opt::just(x) -> x, opt::nil -> 0"),
        Value::Int(7)
    );
    assert!(matches!(
        rejected("case just 42: just x -> x"),
        Cause::Type(Error::Missing(_))
    ));
}

#[test]
fn closed_lambda_is_applied_through_the_constructor() {
    assert_eq!(
        eval(r"case just (\x -> x): just f -> f 8, nil -> 3"),
        Value::Int(8)
    );
    assert_eq!(
        eval(r"case just (\x -> false): just f -> f(5), nil -> true"),
        Value::Bit(false)
    );
    assert!(matches!(
        rejected("case just 42: just f -> f 8, nil -> 3"),
        Cause::Type(Error::ExpectedFunction(_))
    ));
}

#[test]
fn result_parameters_are_distinct_and_branch_inputs_join() {
    let text = "case (if true: ok 42 else: err false): ok x -> x, err _ -> 0";
    let c = compile(text.into()).unwrap();
    assert_eq!(c.program.summary().values, [Point::Int(())].into());
    assert_eq!(eval(text), Value::Int(42));
    let dual = "enum answer 'a 'b = yay 'a | nay 'b
case (if false: answer::yay 2 else: answer::nay false):
    answer::nay x -> x
    answer::yay _ -> true";
    assert_eq!(eval(dual), Value::Bit(false));
    let joined = "enum answer 'a = yay 'a | nay 'a
case (if false: answer::yay 2 else: answer::nay false): answer::nay x -> x, answer::yay _ -> true";
    assert!(
        compile(joined.into())
            .unwrap()
            .program
            .summary()
            .values
            .contains(&Point::Int(()))
    );
}

#[test]
fn imports_disambiguate_bindings_and_shadowed_arms_warn() {
    let unqualified = "enum color = red | green | blue
case color::blue: red -> 1, green -> 2, blue -> 3";
    let c = compile(unqualified.into()).unwrap();
    assert!(matches!(
        c.program.run(32),
        ResultStep::Returned(Value::Int(1))
    ));
    let warnings: Vec<_> = c
        .unreachable
        .iter()
        .map(|r| unqualified[r.clone()].trim())
        .collect();
    assert_eq!(warnings, ["green -> 2", "blue -> 3"]);
    assert_eq!(
        eval(
            "enum color = red | green | blue
use color::*
case blue: red -> 1, green -> 2, blue -> 3"
        ),
        Value::Int(3)
    );
    assert_eq!(
        eval(
            "enum box 'a:
    empty
    wrap 'a
case box::wrap 100:
    box::empty -> 0
    box::wrap(v) -> v"
        ),
        Value::Int(100)
    );
}

#[test]
fn unsupported_patterns_and_syntax_do_not_silently_become_bindings() {
    assert_eq!(
        rejected("case just 42: err x -> 1, _ -> 2"),
        Cause::WrongEnum
    );
    assert_eq!(rejected("case just 42: nil x -> x, _ -> 2"), Cause::Arity);
    assert!(matches!(
        rejected("case just 42: just x if false -> x, _ -> 3"),
        Cause::Unsupported(_)
    ));
    assert!(matches!(
        rejected("case just 42: just nil -> 1, _ -> 3"),
        Cause::Unsupported(_)
    ));
    assert!(matches!(
        rejected("enum duo 'a 'b = pair 'a 'b | none\ncase duo::none: _ -> 7"),
        Cause::Unsupported(_)
    ));
    assert!(matches!(
        rejected("enum box 'a = wrap 'b\ncase box::wrap 2: _ -> 0"),
        Cause::Unknown(_)
    ));
    assert!(matches!(rejected("case just 42: just x ->"), Cause::Syntax));
}

#[test]
fn glob_conflicts_are_ambiguous_only_at_use() {
    let imports = "enum names = err | ok | nil\nuse names::*\n";
    assert_eq!(
        eval(&format!("{imports}case names::nil: _ -> 0")),
        Value::Int(0)
    );
    assert_eq!(
        rejected(&format!("{imports}case nil: _ -> 0")),
        Cause::Ambiguous("nil".into())
    );
    assert_eq!(
        rejected(&format!("{imports}case names::nil: ok -> 1, _ -> 0")),
        Cause::Ambiguous("ok".into())
    );
    assert_eq!(
        eval("use opt::*\nuse opt::*\ncase nil: _ -> 8"),
        Value::Int(8)
    );
}

#[test]
fn reexported_variants_come_from_the_supplied_module() {
    let module = Prelude::load("pub enum maybe 't = yes 't | no\npub use maybe::*".into()).unwrap();
    let c = module
        .compile("case yes 42: no -> 0, yes v -> v".into())
        .unwrap();
    assert!(matches!(
        c.program.run(8),
        ResultStep::Returned(Value::Int(42))
    ));
    assert_eq!(
        module
            .compile("case nil: _ -> 0".into())
            .err()
            .unwrap()
            .cause,
        Cause::Unknown("nil".into())
    );
    let closed = Prelude::load("pub enum maybe 't = yes 't | no".into()).unwrap();
    assert_eq!(
        closed
            .compile("case no: _ -> 0".into())
            .err()
            .unwrap()
            .cause,
        Cause::Unknown("no".into())
    );
    assert!(closed.compile("case maybe::no: _ -> 0".into()).is_ok());
    let bare = Prelude::default();
    assert!(bare.compile("case opt::nil: _ -> 0".into()).is_err());
    assert!(
        bare.compile(
            "enum opt 'a = nil | just 'a\nuse opt::*\ncase just 42: just a -> a, nil -> 0".into()
        )
        .is_ok()
    );
}

#[test]
fn local_declarations_shadow_glob_types_without_mutating_the_prelude() {
    let text = "enum opt = other\ncase opt::other: opt::other -> 3";
    assert_eq!(eval(text), Value::Int(3));
    assert!(matches!(
        rejected("case opt::other: _ -> 3"),
        Cause::Unknown(_)
    ));
    assert_eq!(eval("case opt::nil: _ -> 2"), Value::Int(2));
}

#[test]
fn missing_arm_preserves_the_constructor_spelling() {
    let e = compile("case just 42: just x -> x".into()).err().unwrap();
    assert_eq!(e.constructor.as_deref(), Some("opt::nil"));
    let e =
        compile("enum answer 'a = yep 'a | nope\ncase answer::yep 42: answer::yep x -> x".into())
            .err()
            .unwrap();
    assert_eq!(e.constructor.as_deref(), Some("answer::nope"));
}
