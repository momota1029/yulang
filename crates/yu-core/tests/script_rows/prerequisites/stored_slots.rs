//! StoredDispatch. Prefixes and product projections retain the original
//! closure slot while a generalized binding can number its slots anew.
use super::division::{EFFECTS, VALUES};
use super::*;

#[test]
fn an_already_solved_prefix_does_not_renumber_the_remaining_callee_slots() {
    let source = format!(
        "{VALUES}
my tag x=(x.f,x)
my pair x y=(tag x,tag y,x,y)
my h=pair 1
my p x=(h x,(if true:x else:1.0).f,x)
our read ()=p 1
read ()"
    );
    check(
        &source,
        &[(
            "read",
            "() -> (((bool, int), (int, int), int, int), int, int)",
        )],
    );
    assert_eq!(
        compile(&source).run(&mut Vec::new(), 64).unwrap(),
        ["(((true, 1), (99, 1), 1, 1), 99, 1)"]
    );
}

#[test]
fn a_chosen_dictionary_reaches_the_stored_callee_without_introducing_ask() {
    for (definition, call) in [
        ("my h={first:tag,}", "h.first x"),
        ("my h=(tag,1)", "h.0 x"),
        ("my (g,_)=(tag,1)", "g x"),
        ("my t={g:tag,}\nmy {g}=t", "g x"),
        ("my (_,g)=(1,\\z -> tag z)", "g x"),
        (
            "enum wrap 'a = make 'a\nmy h=wrap::make tag",
            "(case h:wrap::make g -> g x)",
        ),
        (
            "my h=just (\\z -> tag z)",
            "(case h:just g -> g x, nil -> builtin::abort \"empty\")",
        ),
        (
            "my h=[tag]",
            "(case h:[g,..] -> g x, [] -> builtin::abort \"empty\")",
        ),
        ("my ap f y=f y\nmy h=ap tag", "h x"),
        ("my ap=\\g z -> g z\nmy h=ap tag", "h x"),
        ("my ap=\\g z -> g z\nmy h=ap (\\z -> tag z)", "h x"),
        ("my h=\\z -> (z.f,z)", "h x"),
        ("my h=\\z -> tag z\nmy g=h", "g x"),
        ("", "{my h=\\_ -> tag x; h ()}"),
        ("my h={first:\\z -> tag z,}", "h.first x"),
        ("my b={first:tag,}\nmy h=b", "h.first x"),
        ("my ap f y=f y\nmy q=ap tag\nmy h={first:q,}", "h.first x"),
    ] {
        let source = format!(
            "{EFFECTS}
my tag z=(z.f,z)
{definition}
my p x=({call},(if true:x else:1.0).f,x)
our read ()=p 1
catch read (): ask::get(), k -> k 77"
        );
        check(&source, &[("read", "() -> ((int, int), int, int)")]);
        assert_eq!(
            compile(&source).run(&mut Vec::new(), 64).unwrap(),
            ["((99, 1), 99, 1)"],
            "{definition} / {call}",
        );
    }
}

#[test]
fn reopening_a_captured_callback_preserves_the_original_for_other_calls() {
    let source = format!(
        "{VALUES}
my tag x=(x.f,x)
my ap g x=g x
my f=ap tag
my p x=(f x,(if true:x else:1.0).f)
our read ()=(p 1,f 1)
read ()"
    );
    check(
        &source,
        &[("read", "() -> (((int, int), int), (bool, int))")],
    );
    assert_eq!(
        compile(&source).run(&mut Vec::new(), 64).unwrap(),
        ["(((99, 1), 99), (true, 1))"]
    );
}

#[test]
fn a_partially_applied_lambda_preserves_distinct_keys_for_its_captured_arguments() {
    let source = format!(
        "{VALUES}
my tag z=(z.f,z)
my apply=\\f g a b -> (f a,g b)
my first=apply tag
my second=first tag
my p x=(second 1 x,(if true:x else:1.0).f)
our read ()=p 1
read ()"
    );
    check(
        &source,
        &[("read", "() -> (((bool, int), (int, int)), int)")],
    );
    assert_eq!(
        compile(&source).run(&mut Vec::new(), 64).unwrap(),
        ["(((true, 1), (99, 1)), 99)"]
    );
}

#[test]
fn each_pattern_binding_reopens_only_the_selected_value() {
    for binding in ["my (g,k)=(tag,tag)", "my {g,k}={k:tag,g:tag}"] {
        let source = format!(
            "{VALUES}
my tag z=(z.f,z)
{binding}
my p x y=(g x,k y,(if true:x else:1.0).f,(if true:y else:1 / 2).f)
our read ()=p 1 1
read ()"
        );
        check(
            &source,
            &[("read", "() -> ((int, int), (str, int), int, str)")],
        );
        assert_eq!(
            compile(&source).run(&mut Vec::new(), 64).unwrap(),
            ["((99, 1), (\"rat\", 1), 99, \"rat\")"],
            "{binding}"
        );
    }
}

#[test]
fn generalizing_one_callback_does_not_consume_its_siblings_open_requirements() {
    for binding in [
        "my (g,k)=(ap tag,tag)",
        "my {g,k}={k:ap(tag),g:ap tag}",
        "my (g,k)=(\\x -> tag x,tag)",
        "my (g,k)=(tag,\\x -> tag x)",
        "my (g,k)=(\\x -> tag x,\\y -> tag y)",
    ] {
        let source = format!(
            "{VALUES}
my tag z=(z.f,z)
my ap f x=f x
{binding}
my p x y=(g x,k y,(if true:x else:1.0).f,(if true:y else:1 / 2).f)
our read ()=p 1 1
read ()"
        );
        check(
            &source,
            &[("read", "() -> ((int, int), (str, int), int, str)")],
        );
        assert_eq!(
            compile(&source).run(&mut Vec::new(), 64).unwrap(),
            ["((99, 1), (\"rat\", 1), 99, \"rat\")"],
            "{binding}"
        );
    }
}

#[test]
fn the_two_projection_slots_keep_distinct_associated_rows() {
    let source = format!(
        "{EFFECTS}
my tag z=(z.f,z)
my ap f x=f x
my (g,k)=(ap tag,tag)
my p x y=(g x,k y,(if true:x else:1.0).f,(if true:y else:1 / 2).f)
our read ()=p 1 1
my run (x: [log] _) = catch x:
    log::get(), k -> run(k 73)
    v -> v
run(read())"
    );
    check(
        &source,
        &[("read", "() -> [log] ((int, int), (int, int), int, int)")],
    );
    assert_eq!(
        compile(&source).run(&mut Vec::new(), 64).unwrap(),
        ["((99, 1), (73, 1), 99, 73)"]
    );
}

#[test]
fn two_direct_projections_can_select_different_dictionaries_in_one_call() {
    for (definition, first, second) in [
        ("my h=(tag,tag)", "h.0", "h.1"),
        ("my h=(ap tag,tag)", "h.1", "h.0"),
        ("my h=(tag,tag,tag)", "h.2", "h.1"),
        ("my h={left:tag,right:tag}", "h.right", "h.left"),
        ("my h=(tag,tag)", "h.0", "h.0"),
        (r"my h=(tag,\x -> (x.f,x))", "h.0", "h.1"),
        (r"my h=(tag,\x -> (x.f,x))", "h.1", "h.0"),
    ] {
        let source = format!(
            "{VALUES}
my tag z=(z.f,z)
my ap f x=f x
{definition}
my p x y=({first} x,{second} y,(if true:x else:1.0).f,(if true:y else:1 / 2).f)
our read ()=(p 1 1,{first} 1)
read ()"
        );
        check(
            &source,
            &[(
                "read",
                "() -> (((int, int), (str, int), int, str), (bool, int))",
            )],
        );
        assert_eq!(
            compile(&source).run(&mut Vec::new(), 64).unwrap(),
            [r#"(((99, 1), ("rat", 1), 99, "rat"), (true, 1))"#],
            "{definition}"
        );
    }
}

#[test]
fn a_direct_projection_preserves_the_selected_row_with_separate_sibling_uses() {
    let source = format!(
        "{EFFECTS}
my tag z=(z.f,z)
my h=(tag,tag)
my p x y=(h.0 x,h.1 y,(if true:x else:1.0).f,(if true:y else:1 / 2).f)
our read ()=p 1 1
my run (x: [log] _) = catch x:
    log::get(), k -> run(k 73)
    v -> v
run(read())"
    );
    check(
        &source,
        &[("read", "() -> [log] ((int, int), (int, int), int, int)")],
    );
    assert_eq!(
        compile(&source).run(&mut Vec::new(), 64).unwrap(),
        ["((99, 1), (73, 1), 99, 73)"]
    );
}

#[test]
fn projecting_a_dictionary_still_requires_an_actual_witness() {
    for call in ["h.0 true", "h.1 true"] {
        let source = format!(
            "{VALUES}
my tag z=(z.f,z)
my h=(tag,tag)
our read ()={call}
read ()"
        );
        assert!(matches!(reject(source),
            Cause::MissingImpl { method, receiver } if method=="f" && receiver=="bool"));
    }
}

#[test]
fn a_missing_dictionary_points_at_the_selected_method_even_if_visited_last() {
    for field in [0, 1] {
        for caller in [
            format!("our read ()=h.{field} true"),
            format!("my use_field x=h.{field} x\nour read ()=use_field true"),
            format!("my pass h=h\nour read ()=(pass h).{field} true"),
            format!("my pass h=h\nmy use_field x=(pass h).{field} x\nour read ()=use_field true"),
        ] {
            let source = format!(
                "{VALUES}
my tag z=(z.f,z)
my h=(tag,\\x -> (x.f,x))
{caller}
read ()"
            );
            let start = source.match_indices(".f,").nth(field).unwrap().0 + 1;
            let d = Prelude::standard()
                .unwrap()
                .compile_script(source.into())
                .err()
                .expect("no F bool impl");
            assert!(
                matches!(d.cause,Cause::MissingImpl { method, receiver } if method=="f" && receiver=="bool")
            );
            assert_eq!(d.range, start..start + 1, "{caller}");
        }
    }
}

#[test]
fn forwarded_products_use_only_their_observable_dictionary_components() {
    for (definition, expression) in [
        ("my h=(tag,tag)", "(pass h).1"),
        ("my h={left:tag,right:tag}", "(pass h).left"),
        ("my h=(tag,tag)", "(pass (pass h)).1"),
        ("my h=(tag,tag)\nmy twice h=(h,h)", "(twice h).0.1"),
        ("my h=((tag,tag),tag)", "h.0.0"),
        ("my h=(tag,tag,1)", "h.0"),
        (r"my h=(tag,\a -> (a.f,a))", "(pass h).1"),
    ] {
        let source = format!(
            "{VALUES}
my tag z=(z.f,z)
my pass h=h
{definition}
my p x=({expression} x,(if true:x else:1.0).f,x)
our read ()=(p 1,{expression} 1)
read ()"
        );
        check(
            &source,
            &[("read", "() -> (((int, int), int, int), (bool, int))")],
        );
        assert_eq!(
            compile(&source).run(&mut Vec::new(), 64).unwrap(),
            ["(((99, 1), 99, 1), (true, 1))"],
            "{expression}"
        );
    }
}

#[test]
fn independent_indirect_calls_may_differ_in_value_representation_and_effect() {
    let source = format!(
        "{EFFECTS}
my tag z=(z.f,z)
my h=(tag,tag)
my pass h=h
my p x y=((pass h).0 x,(pass h).1 y,(if true:x else:1.0).f,(if true:y else:1 / 2).f)
our read ()=p 1 1
my run (x: [log] _) = catch x:
    log::get(), k -> run(k 73)
    v -> v
run(read())"
    );
    check(
        &source,
        &[("read", "() -> [log] ((int, int), (int, int), int, int)")],
    );
    assert_eq!(
        compile(&source).run(&mut Vec::new(), 64).unwrap(),
        ["((99, 1), (73, 1), 99, 73)"]
    );
}
