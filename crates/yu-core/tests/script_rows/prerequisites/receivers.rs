//! RoleReceiver. A scalar input is a set of variables plus a lower bound.
use super::division::{EFFECTS, VALUES};
use super::*;

#[test]
fn a_concrete_branch_survives_two_rounds_of_generalization() {
    let source = format!(
        "{VALUES}
my g y=(if true: 1 else: y).f
our p x=g x
our read ()=(p 1,p (1 / 2),p 1.0)
read ()"
    );
    check(
        &source,
        &[
            ("p", "'a -> 'b where ('a | int): F(v = 'b)"),
            ("read", "() -> (bool, str, int)"),
        ],
    );
    assert_eq!(
        compile(&source).run(&mut Vec::new(), 64).unwrap(),
        ["(true, \"rat\", 99)"]
    );
}

#[test]
fn reopen_a_pending_division_alongside_a_fixed_sibling() {
    let source = format!(
        "{EFFECTS}
our p x=(if true: 1 else: x / 2).f
our halves ()=p 1
our decimals ()=p 1.0
(catch halves (): log::get(), k -> k 36, decimals ())"
    );
    check(
        &source,
        &[
            (
                "p",
                "'a -> ['e] 'b where ('c | int): F(v = 'b, e = 'e), ('a | int): Div(out = 'c)",
            ),
            ("halves", "() -> [log] int"),
            ("decimals", "() -> int"),
        ],
    );
    assert_eq!(
        compile(&source).run(&mut Vec::new(), 64).unwrap(),
        ["(36, 99)"]
    );
}

#[test]
fn a_receiver_cannot_widen_other_occurrences_of_its_argument() {
    let source = format!(
        "{VALUES}
our p x=((if true: x else: 1.0).f,x)
our read ()=p 1
read ()"
    );
    check(
        &source,
        &[
            ("p", "'a -> ('b, 'a) where ('a | float): F(v = 'b)"),
            ("read", "() -> (int, int)"),
        ],
    );
    assert_eq!(
        compile(&source).run(&mut Vec::new(), 64).unwrap(),
        ["(99, 1)"]
    );
}

#[test]
fn a_missing_dictionary_is_reported_for_the_wider_key() {
    let prefix = VALUES.split_once("impl F float").unwrap().0;
    let source = format!(
        "{prefix}
my p x=(if true: x else: 1.0).f
our read ()=p 1"
    );
    assert!(matches!(reject(source),
        Cause::MissingImpl { method, receiver } if method == "f" && receiver == "float"));
}

#[test]
fn grouped_uses_convert_only_at_the_selected_method() {
    for body in [
        "(x.f,(if true: x else: 1.0).f,x)",
        "((if true: x else: 1.0).f,x.f,x)",
    ] {
        let source = format!(
            "{EFFECTS}
our p x={body}
our read ()=p 1
catch read (): ask::get(),_ -> (42,42,42)"
        );
        check(
            &source,
            &[
                (
                    "p",
                    "'a -> ['e] ('b, 'b, 'a) where ('a | float): F(v = 'b, e = 'e)",
                ),
                ("read", "() -> (int, int, int)"),
            ],
        );
        assert_eq!(
            compile(&source).run(&mut Vec::new(), 64).unwrap(),
            ["(99, 99, 1)"]
        );
    }
}

#[test]
fn a_shared_witness_connects_both_arguments_even_if_one_branch_is_never_taken() {
    let source = format!(
        "{VALUES}
our p x y=((if true: x else: y).f,x.f,y.f)
our read ()=(p 1 (1 / 2),p 1 1.0)
read ()"
    );
    check(
        &source,
        &[
            ("p", "'a -> 'b -> ('c, 'c, 'c) where ('a | 'b): F(v = 'c)"),
            ("read", "() -> ((str, str, str), (int, int, int))"),
        ],
    );
    assert_eq!(
        compile(&source).run(&mut Vec::new(), 64).unwrap(),
        ["((\"rat\", \"rat\", \"rat\"), (99, 99, 99))"]
    );
}

#[test]
fn unrelated_receivers_of_the_same_role_keep_separate_keys() {
    let source = format!(
        "{VALUES}
my p x y=(x.f,(if true: y else: 1.0).f)
our read ()=p 1 1
read ()"
    );
    check(&source, &[("read", "() -> (bool, int)")]);
    assert_eq!(
        compile(&source).run(&mut Vec::new(), 64).unwrap(),
        ["(true, 99)"]
    );
}

#[test]
fn pass_the_dictionary_without_widening_a_second_use_of_the_argument() {
    for (defs, call) in [
        ("my tag x=(x.f,x)", "tag x"),
        ("my tag x=(x.f,x)", "tag(x)"),
        ("my wrap x=(x.f,x)\nmy tag z=wrap z", "tag x"),
    ] {
        let source = format!(
            "{EFFECTS}
{defs}
my p x=({call},(if true: x else: 1.0).f,x)
our read ()=p 1
catch read (): ask::get(),_ -> ((42,42),42,42)"
        );
        check(&source, &[("read", "() -> ((int, int), int, int)")]);
        assert_eq!(
            compile(&source).run(&mut Vec::new(), 64).unwrap(),
            ["((99, 1), 99, 1)"]
        );
    }
}

#[test]
fn two_slots_in_one_call_can_require_different_dictionaries() {
    for (call, ty, value) in [
        (
            "tag 1 x",
            "((bool, int, int, int), int, int)",
            "((true, 99, 1, 1), 99, 1)",
        ),
        (
            "tag(x,1)",
            "((int, bool, int, int), int, int)",
            "((99, true, 1, 1), 99, 1)",
        ),
    ] {
        let source = format!(
            "{VALUES}
my tag a b=(a.f,b.f,a,b)
my p x=({call},(if true: x else: 1.0).f,x)
our read ()=p 1
read ()"
        );
        check(&source, &[("read", &format!("() -> {ty}"))]);
        assert_eq!(compile(&source).run(&mut Vec::new(), 64).unwrap(), [value]);
    }
}

#[test]
fn dictionary_slots_are_local_to_the_application() {
    let source = format!(
        "{VALUES}
my tag x=(x.f,x)
my p x=(tag 1,tag x,(if true: x else: 1.0).f,x)
our read ()=p 1
read ()"
    );
    check(
        &source,
        &[("read", "() -> ((bool, int), (int, int), int, int)")],
    );
    assert_eq!(
        compile(&source).run(&mut Vec::new(), 64).unwrap(),
        ["((true, 1), (99, 1), 99, 1)"]
    );
}

#[test]
fn related_methods_preserve_the_same_associated_value() {
    let source = "role F 'a:
    type v
    our a.f: v
    our a.g: v
impl F int {type v=bool; our x.f=true; our x.g=false}
impl F float {type v=int; our x.f=99; our x.g=37}
my tag x=(x.f,x.g,x)
my p x=(tag x,(if true: x else: 1.0).f,x)
our read ()=p 1
read ()";
    check(source, &[("read", "() -> ((int, int, int), int, int)")]);
    assert_eq!(
        compile(source).run(&mut Vec::new(), 64).unwrap(),
        ["((99, 37, 1), 99, 1)"]
    );
}

#[test]
fn a_callback_keeps_the_role_selected_before_the_call() {
    for (definition, call) in [
        ("my alias=tag", "alias x"),
        ("my app f y=f y", "app tag x"),
        ("", "{h:tag,}.h x"),
        ("", "{my g _=(x.f,x); g ()}"),
        ("", "{my g _=tag x; g ()}"),
        ("my outer _=\\z -> tag z", "outer () x"),
    ] {
        let source = format!(
            "{EFFECTS}
my tag x=(x.f,x)
{definition}
my p x=({call},(if true:x else:1.0).f,x)
our read ()=p 1
catch read (): ask::get(),k -> k 77"
        );
        check(&source, &[("read", "() -> ((int, int), int, int)")]);
        assert_eq!(
            compile(&source).run(&mut Vec::new(), 64).unwrap(),
            ["((99, 1), 99, 1)"],
            "{call}",
        );
    }
}

#[test]
fn aliased_and_captured_slots_do_not_interfere() {
    for call in ["apply alias x y", "{my g _=pair x y; g ()}"] {
        let source = format!(
            "{VALUES}
my tag x=(x.f,x)
my pair a b=(tag a,tag b,a,b)
my alias=pair
my apply g a b=g a b
my p x y=({call},(if true:x else:1.0).f,(if true:y else:1 / 2).f)
our read ()=p 1 1
read ()"
        );
        check(
            &source,
            &[(
                "read",
                "() -> (((int, int), (str, int), int, int), int, str)",
            )],
        );
        assert_eq!(
            compile(&source).run(&mut Vec::new(), 64).unwrap(),
            ["(((99, 1), (\"rat\", 1), 1, 1), 99, \"rat\")"],
            "{call}",
        );
    }
}
