//! DivisionWave. An eager choice of F int loses a value or an effect.
use super::*;

pub(super) const VALUES: &str = r#"role F 'a:
    type v
    our a.f: v
impl F int {type v=bool; our x.f=true}
impl F float {type v=int; our x.f=99}
impl F rat {type v=str; our x.f = "rat"}"#;

pub(super) const EFFECTS: &str = "act ask:
    our get: () -> int
act log:
    our get: () -> int
role F 'a:
    type v
    type e
    our a.f: [e] v
impl F int {type v=int; type e=[ask]; our x.f=ask::get()}
impl F float {type v=int; type e=[]; our x.f=99}
impl F rat {type v=int; type e=[log]; our x.f=log::get()}
impl F bool {type v=int; type e=[]; our x.f=5}
impl F str {type v=float; type e=[]; our x.f=1.0}";

#[test]
fn a_pending_division_is_not_the_empty_lower_bound() {
    for expression in [
        "(1 / 2).f",
        "(1.div 2).f",
        "((1 / 2) + 1).f",
        "(if true: 1 else: 1 / 2).f",
        "(box {v:1 / 2}).v.f",
        "first 1 (1 / 2)",
    ] {
        let source = format!(
            "{VALUES}
struct box 't {{v:'t}}
my first (x:'a) (y:'a)=x.f
our read ()={expression}
read ()"
        );
        check(&source, &[("read", "() -> str")]);
        assert_eq!(
            compile(&source).run(&mut Vec::new(), 64).unwrap(),
            ["\"rat\""]
        );
    }
}

#[test]
fn an_associated_output_can_wake_one_or_more_divisions_before_the_next_choice() {
    for (expression, ty, value) in [
        ("(true.f / 2).f", "() -> [log] int", "36"),
        ("((true.f / 2) / 3).f", "() -> [log] int", "36"),
        ("((true.f / 2) + (true.f / 3)).f", "() -> [log] int", "36"),
        ("(\"a\".f / 2).f", "() -> int", "99"),
    ] {
        let source = format!(
            "{EFFECTS}
our read ()={expression}
catch (catch read (): ask::get(),_ -> 42): log::get(),_ -> 36"
        );
        check(&source, &[("read", ty)]);
        assert_eq!(compile(&source).run(&mut Vec::new(), 64).unwrap(), [value]);
    }
}

#[test]
fn the_result_of_open_division_is_named_before_its_consumers_are_projected() {
    let source = format!(
        "{EFFECTS}
our p x=(x / 2).f
our read ()=(p 1,p 1.0)
catch read (): log::get(), k -> k 36"
    );
    check(
        &source,
        &[
            (
                "p",
                "'a -> ['e] 'b where 'c: F(v = 'b, e = 'e), ('a | int): Div(out = 'c)",
            ),
            ("read", "() -> [log] (int, int)"),
        ],
    );
    assert_eq!(
        compile(&source).run(&mut Vec::new(), 64).unwrap(),
        ["(36, 99)"]
    );
}

#[test]
fn missing_rat_dictionary_is_rejected_even_in_an_unused_function() {
    let prefix = VALUES.split_once("impl F rat").unwrap().0;
    for body in ["(1 / 2).f", "(q 1 2).f", "first 1 (1 / 2)"] {
        let source = format!(
            "{prefix}
my first (x:'a) (y:'a)=x.f
my q x y=x / y
our read ()={body}"
        );
        assert!(matches!(
            reject(source),
            Cause::MissingImpl { method, receiver } if method == "f" && receiver == "rat"
        ));
    }
}
