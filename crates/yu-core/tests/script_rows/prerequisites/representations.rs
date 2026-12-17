//! DispatchRepresentation. The same polymorphic function needs different
//! evidence at different calls. The branch alone cannot select a dictionary.
use super::*;

#[path = "representations/registers.rs"]
mod registers;

const TAG: &str = "role F 'a:
    type v
    our a.f: v
impl F int {type v=bool; our x.f=true}
impl F float {type v=int; our x.f=99}
struct cell 't {a:'t,b:'t}
my tag x=x.f
my go f x=f x
my get {a=1.0}=a
my choose x=case x: just n -> n, nil -> 2.0";

#[test]
fn carry_the_join_key_through_a_shared_callee() {
    for value in [
        "get(a=1)",
        "choose (just 1)",
        "case just 1: just n -> n, nil -> 2.0",
        "(cell {a:(1,true),b:(2.0,true)}).a.0",
        "(cell {a:{v:1,},b:{v:2.0,}}).a.v",
        r"(cell {a:(\() -> 1),b:(\() -> 2.0)}).a()",
        "case (cell {a:just 1,b:just 2.0}).a: just n -> n, nil -> 0",
        "if true: 1 else: 2.0",
    ] {
        for apply in ["tag", "go tag"] {
            let source = format!("{TAG}\nour read ()=({apply} ({value}),tag 1,tag 1.0)\nread ()");
            check(&source, &[("read", "() -> (int, bool, int)")]);
            assert_eq!(
                compile(&source).run(&mut Vec::new(), 64).unwrap(),
                ["(99, true, 99)"],
                "{source}"
            );
        }
    }
}

const EFFECT: &str = "act ask:
    our get: () -> int
role F 'a:
    type v
    type e
    our a.f: [e] v
impl F int {type v=int; type e=[ask]; our x.f=ask::get()}
impl F float {type v=int; type e=[]; our x.f=99}";

#[test]
fn the_selected_body_must_have_the_promised_row() {
    for (bind, expr, row) in [
        ("my get {a=1.0}=a", "(get {a:1,}).f", ""),
        ("my get x=case x: {a=1.0} -> a", "(get {a:1,}).f", ""),
        ("my get x=catch x: {a=1.0} -> a", "(get {a:1,}).f", ""),
        ("my get x={my {a=1.0}=x; a}", "(get {a:1,}).f", ""),
        ("my get {a=1}=a", "{my r:{a?:float}={}; (get r).f}", ""),
        ("my get {a={ask::get(); 1.0}}=a", "(get {a:1,}).f", "[ask] "),
        ("", "(case just 1: just x -> x, nil -> 2.0).f", ""),
    ] {
        let src =
            format!("{EFFECT}\n{bind}\nour read ()={expr}\ncatch read (): ask::get(),_ -> 42");
        check(&src, &[("read", &format!("() -> {row}int"))]);
        assert_eq!(
            compile(&src).run(&mut Vec::new(), 64).unwrap(),
            ["99"],
            "{src}"
        );
    }
}

#[test]
fn exact_rationals_and_their_numeric_supertype_choose_different_keys() {
    let src = format!(
        "{TAG}
impl F rat {{type v=str; our x.f = \"rat\"}}
my other {{a=1 / 2}}=a
our read ()=(tag (other(a=1)), tag (other(a=1.5)), tag 1)
read ()"
    );
    check(&src, &[("read", "() -> (str, int, bool)")]);
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 64).unwrap(),
        ["(\"rat\", 99, true)"]
    );
}

#[test]
fn choosing_a_branch_does_not_choose_its_dictionary() {
    for (definitions, input) in [
        ("", "case just x: just n -> n, nil -> y"),
        ("", "(cell {a:(x,true),b:(y,true)}).a.0"),
        ("", "(cell {a:{v:x,},b:{v:y,}}).a.v"),
        ("", r"(cell {a:(\() -> x),b:(\() -> y)}).a()"),
        ("my pick b {a=b}=a", "pick y {a:x,}"),
    ] {
        for apply in ["tag", "go tag"] {
            let src = format!(
                "{TAG}\n{definitions}\nmy inside x y={apply} ({input})\n\
                 our read ()=(inside 1 2.0,inside 1 2,inside 1.0 2)\nread ()"
            );
            check(&src, &[("read", "() -> (int, bool, int)")]);
            assert_eq!(
                compile(&src).run(&mut Vec::new(), 64).unwrap(),
                ["(99, true, 99)"],
                "{src}"
            );
        }
    }
}

#[test]
fn calls_of_one_parameter_share_the_instantiated_domain() {
    for body in ["(f x,f y)", "(f(x),f(y))", "(f(x),f y)"] {
        let src = format!(
            "{TAG}\nmy pair f x y={body}\nour read ()=(pair tag 1 1.0,pair tag 1 2)\nread ()"
        );
        check(&src, &[("read", "() -> ((int, int), (bool, bool))")]);
        assert_eq!(
            compile(&src).run(&mut Vec::new(), 64).unwrap(),
            ["((99, 99), (true, true))"],
            "{src}"
        );
    }
}

#[test]
fn a_repeated_parameter_contributes_even_if_unused() {
    let src = format!(
        "{EFFECT}
my call (x:'a) (y:'a)=x.f
our read ()=call 1 1.0
catch read (): ask::get(),_ -> 42"
    );
    check(&src, &[("read", "() -> int")]);
    assert_eq!(compile(&src).run(&mut Vec::new(), 64).unwrap(), ["99"]);
}

#[test]
fn transfer_the_interface_of_a_projected_value_before_specialization() {
    for (params, expression, values) in [
        ("p", "case just p.x: just n -> n, nil -> p.y", "{x:1,y:2.0}"),
        (
            "p",
            "case just p.x(): just n -> n, nil -> p.y()",
            r"{x:(\() -> 1),y:(\() -> 2.0)}",
        ),
        (
            "x g",
            "case just x: just n -> n, nil -> g()",
            r"1 (\() -> 2.0)",
        ),
        (
            "f g",
            "case just (f()): just n -> n, nil -> g()",
            r"(\() -> 1) (\() -> 2.0)",
        ),
    ] {
        for branch in ["({VALUE}).f", "tag ({VALUE})", "go tag ({VALUE})"] {
            let body = branch.replace("{VALUE}", expression);
            let source = format!(
                "{TAG}\nmy original {params}={body}\nmy alias=original\nmy other=alias\n\
                 our read ()=helper ()\nmy helper ()=other {values}\nread ()"
            );
            check(&source, &[("read", "() -> int")]);
            assert_eq!(
                compile(&source).run(&mut Vec::new(), 64).unwrap(),
                ["99"],
                "{source}"
            );
        }
    }
}

#[test]
fn multiple_uses_of_one_alias_have_independent_type_inputs() {
    let source = format!(
        "{TAG}\nmy original p=(case just p.x: just n -> n, nil -> p.y).f\nmy alias=original\n\
        our read ()=(alias {{x:1,y:2.0}},alias {{x:1,y:2}},alias {{x:1.0,y:2}})\nread ()"
    );
    check(&source, &[("read", "() -> (int, bool, int)")]);
    assert_eq!(
        compile(&source).run(&mut Vec::new(), 64).unwrap(),
        ["(99, true, 99)"]
    );
}

#[test]
fn passing_the_result_type_of_an_unused_callback_never_calls_it() {
    let source = format!(
        "{EFFECT}\nmy original p=(case just p.x(): just n -> n, nil -> p.y()).f\nmy alias=original\n\
        our read ()=alias {{x:(\\() -> 1),y:(\\() -> {{ask::get(); 2.0}})}}\n\
        catch read (): ask::get(), _ -> 42"
    );
    check(&source, &[("read", "() -> [ask] int")]);
    assert_eq!(compile(&source).run(&mut Vec::new(), 64).unwrap(), ["99"]);
}
