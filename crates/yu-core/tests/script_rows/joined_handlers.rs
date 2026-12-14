//! §7.3. Distinct permission paths can have identical public occurrences.
use super::*;
use yu_core::effect::infer::Row;

const DEFS: &str = "act a:
    our get: () -> int
act b:
    our get: () -> int
my ha(x:[a] _) = catch x: a::get(), k -> ha(k 4)
my hb(x:[b] _) = catch x: b::get(), k -> hb(k 5)
";
const BOTH: &str = "bool -> 'a [_[a, 'e][b, 'e]] -> ['e] 'a";
const RUN: &str = "
my run c d = catch use_it c d:
    a::get(), k -> k 10
    b::get(), k -> k 20
(run true true,run true false,run false true,run false false)";

#[test]
fn conditional_choice_precedes_evaluation_of_the_computation() {
    for (choice, call, answer) in [
        (
            "if c: ha else: hb",
            "h c (if d: a::get() else: b::get())",
            "(4, 20, 10, 5)",
        ),
        (
            "if c: hb else: ha",
            "h(c)(if d: a::get() else: b::get())",
            "(10, 5, 4, 20)",
        ),
        (
            "if c: ha else: hb",
            "h(c, if d: a::get() else: b::get())",
            "(4, 20, 10, 5)",
        ),
        (
            "if c: ha else: hb",
            "(if d: a::get() else: b::get()) | (h c)",
            "(4, 20, 10, 5)",
        ),
    ] {
        let src = format!("{DEFS}our h c={choice}\nour use_it c d={call}{RUN}");
        check(
            &src,
            &[("h", BOTH), ("use_it", "bool -> bool -> [a, b] int")],
        );
        assert_eq!(compile(&src).run(&mut Vec::new(), 256).unwrap(), [answer]);
    }
}

#[test]
fn positional_arguments_wait_for_the_selected_callee() {
    for call in [
        "h c (a::get())",
        "h(c, a::get())",
        "id(h, c, a::get())",
        "(\\x -> x)(h, c, a::get())",
    ] {
        let src = format!(
            "{DEFS}my id x=x
our h c=if c: ha else: id
our g c={call}
my outside(x:[a] _)=catch x: a::get(),k -> k 10
(outside (g true),outside (g false))"
        );
        check(
            &src,
            &[
                ("h", "bool -> 'a ['e[a, 'e]] -> ['e] 'a"),
                ("g", "bool -> [a] int"),
            ],
        );
        assert_eq!(
            compile(&src).run(&mut Vec::new(), 128).unwrap(),
            ["(4, 10)"]
        );
    }
}

#[test]
fn the_named_field_can_supply_the_entire_returned_arrow() {
    let src = format!(
        "{DEFS}my id x=x
our pick {{y}}=y
our f ()=pick(a::get(),y=ha)
our g c=pick(a::get(),y=(if c: ha else: id))
my outside(x:[a] _)=catch x: a::get(),k -> k 10
(f(),outside(g true),outside(g false))"
    );
    check(
        &src,
        &[
            ("pick", "{y: 'a} -> 'a"),
            ("f", "() -> int"),
            ("g", "bool -> [a] int"),
        ],
    );
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 128).unwrap(),
        ["(4, 4, 10)"]
    );
}

#[test]
fn discarded_output_does_not_hide_a_named_fields_calling_convention() {
    for (value, order, roots) in [
        ("if c: ha else: id", "2\n1\n2\n1\n", "(4, 10)"),
        ("id", "1\n2\n1\n2\n", "(10, 10)"),
    ] {
        let src = format!(
            "{DEFS}my id x=x
my pick {{y}}=y
my g c=pick(({{say 1; a::get()}}), y=({{say 2; {value}}}))
my outside(x:[a] _)=catch x: a::get(),k -> k 10
(outside(g true),outside(g false))"
        );
        let mut log = Vec::new();
        assert_eq!(compile(&src).run(&mut log, 128).unwrap(), [roots]);
        assert_eq!(log, order.as_bytes());
    }
}

#[test]
fn a_pure_named_selector_keeps_the_full_row_of_the_strict_path() {
    for (on, value) in [("true", "4"), ("false", "10")] {
        let src = format!(
            "{DEFS}my id x=x
my choose ()={on}
our h {{on=true}}=if on: ha else: id
our g ()=h(a::get(), on=choose())
my outside(x:[a] _)=catch x: a::get(),k -> k 10
outside (g ())"
        );
        check(
            &src,
            &[
                ("h", "{on?: bool} -> 'a ['e[a, 'e]] -> ['e] 'a"),
                ("g", "() -> [a] int"),
            ],
        );
        assert_eq!(compile(&src).run(&mut Vec::new(), 128).unwrap(), [value]);
    }
}

#[test]
fn a_later_named_selector_can_resume_with_each_kind_of_target() {
    for (choice, roots) in [
        ("if on: ha else: id", "410"),
        ("if on: id else: ha", "1004"),
    ] {
        for call in ["h(a::get(), on=sel::pick())", "h(on=sel::pick(), a::get())"] {
            let src = format!(
                "{DEFS}my id x=x
act sel:
    our pick: () -> bool
our h {{on=true}}={choice}
our g ()={call}
my outside(x:[a] _)=catch x: a::get(),k -> k 10
my both(x:[sel] _)=catch x: sel::pick(),k -> k true * 100 + k false
both (outside (g ()))"
            );
            check(
                &src,
                &[
                    ("h", "{on?: bool} -> 'a ['e[a, 'e]] -> ['e] 'a"),
                    ("g", "() -> [a, sel] int"),
                ],
            );
            assert_eq!(compile(&src).run(&mut Vec::new(), 256).unwrap(), [roots]);
        }
    }
}

#[test]
fn a_reinstalled_arm_selects_the_argument_contract_before_forcing_it() {
    for (normal, stop, want) in [("id", "ha", "(13, 7)"), ("ha", "id", "(7, 13)")] {
        for call in ["f (a::get())", "f(a::get())", "a::get() | f"] {
            let src = format!(
                r#"{DEFS}my id x=x
my outside(x:[a] _) = catch x: a::get(), k -> outside(k 10)
act ask:
    our get: () -> int
    our stop: () -> int
my h (x:[ask] _) = catch x:
    ask::get(), k -> {{my f=h(k 4); my n={call}; \x -> n+x}}
    ask::stop(), _ -> {stop}
our run c = h(({{my n=ask::get(); my m=if c: ask::stop() else: 1; {normal}}}), 3)"#
            );
            check(&src, &[("run", "bool -> [a] int")]);
            let used = format!("{src}\n(outside (run false), outside (run true))");
            assert_eq!(compile(&used).run(&mut Vec::new(), 64).unwrap(), [want]);
        }
    }
}

#[test]
fn an_argument_can_follow_a_handler_in_the_same_call() {
    let src = "act a:
    our get: () -> int
my h(x:[a] _)=catch x: a::get(),k -> k 4
my id x=x
our g ()=h(id,42)
our f ()=id(h,id,23)
(g(),f())";
    check(src, &[("g", "() -> int"), ("f", "() -> int")]);
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["(42, 23)"]
    );
}

#[test]
fn constant_tests_do_not_change_the_join() {
    let src = format!(
        "{DEFS}our f ()=(if true: ha else: hb) (if true: a::get() else: b::get())
my selected=if true: ha else: hb
our g ()=selected (if true: a::get() else: b::get())
catch g ():
    a::get(), k -> k 10
    b::get(), k -> k 20"
    );
    check(
        &src,
        &[("f", "() -> [a, b] int"), ("g", "() -> [a, b] int")],
    );
    assert_eq!(compile(&src).run(&mut Vec::new(), 128).unwrap(), ["4"]);
}

#[test]
fn a_stored_choice_keeps_independent_permission_paths() {
    let src = format!("{DEFS}our selected=if true: ha else: hb");
    check(&src, &[("selected", "'_a [_[a, 'e][b, 'e]] -> ['e] '_a")]);
    for (left, right) in [("a", "b"), ("b", "a")] {
        let src = format!(
            "{DEFS}my id x=x
our p=id id
our f ()=p h{left} ({left}::get())
our g ()=p h{right} ({right}::get())
(f (),g ())"
        );
        check(
            &src,
            &[
                (
                    "p",
                    "(('_a | int) -> ['e] '_b) -> '_a [_[a, 'e1][b, 'e1]] -> ['e, 'e1] ('_b | '_a | int)",
                ),
                ("f", "() -> int"),
                ("g", "() -> int"),
            ],
        );
        let answer = if left == "a" { "(4, 5)" } else { "(5, 4)" };
        assert_eq!(compile(&src).run(&mut Vec::new(), 128).unwrap(), [answer]);
    }
}

#[test]
fn a_weak_alias_and_a_conditional_use_the_same_residual_rule() {
    for (right, result, roots) in [
        ("hb", "bool -> [a, b] int", "(4, 20, 10, 5)"),
        ("ha", "bool -> [b] int", "(4, 20, 4, 20)"),
    ] {
        let src = format!(
            "{DEFS}my id x=x
my p=id id
my q=p
our f d=p ha (if d: a::get() else: b::get())
our g d=q {right} (if d: a::get() else: b::get())
my catch_a(x:[a] _)=catch x: a::get(), k -> k 10
my catch_b(x:[b] _)=catch x: b::get(), k -> k 20
(catch_b (catch_a (f true)),catch_b (catch_a (f false)),
 catch_b (catch_a (g true)),catch_b (catch_a (g false)))"
        );
        check(&src, &[("f", result), ("g", result)]);
        assert_eq!(compile(&src).run(&mut Vec::new(), 256).unwrap(), [roots]);
    }
}

#[test]
fn residuals_used_at_different_stages_do_not_cooccur() {
    let src = format!(
        "{DEFS}my f(x:[a] _) = {{my y=ha x; \\n -> y}}
my g(x:[b] _,n)=hb x
our h c=if c: f else: g
our ra ()=a::get()
our rb ()=b::get()"
    );
    check(
        &src,
        &[
            ("h", "bool -> 'a [_[a, 'e][b, 'e1]] -> ['e] any -> ['e1] 'a"),
            ("ra", "() -> [a] int"),
            ("rb", "() -> [b] int"),
        ],
    );
    let script = compile(&src);
    let schemes = script.schemes();
    let raw = |i: usize| {
        schemes[i]
            .1
            .activate(&[], &[Row::new()])
            .unwrap()
            .steps
            .remove(0)
    };
    let (a, b) = (raw(1), raw(2));
    let both = &a | &b;
    let active = schemes[0]
        .1
        .activate(&[], &[Row::new(), both, Row::new()])
        .unwrap();
    assert_eq!(active.steps, [Row::new(), b, a]);
}

#[test]
fn subtraction_requires_every_path_for_each_operation() {
    let src = "act a:
    our get: () -> int
    our post: () -> int
my ha(x:[a] _) = catch x: a::get(), k -> ha(k 4)
my hb(x:[a] _) = catch x: a::post(), k -> hb(k 5)
our h c=if c: ha else: hb
our read ()=a::get()
our write ()=a::post()";
    let script = compile(src);
    let schemes = script.schemes();
    let raw = |i: usize| {
        schemes[i]
            .1
            .activate(&[], &[Row::new()])
            .unwrap()
            .steps
            .remove(0)
    };
    let both = &raw(1) | &raw(2);
    assert_eq!(both.len(), 2);
    let active = schemes[0]
        .1
        .activate(&[], &[Row::new(), both.clone()])
        .unwrap();
    assert_eq!(active.steps, [Row::new(), both]);

    let src = format!(
        "{DEFS}my hab(x:[a,b] _) = catch x:
    a::get(), k -> hab(k 4)
    b::get(), k -> hab(k 5)
our h c=if c: ha else: hab
our use_it c d=h c (if d: a::get() else: b::get())
our only c=h c (a::get())"
    );
    check(
        &src,
        &[
            ("h", "bool -> 'a [_[a, 'e][a, b, 'e]] -> ['e] 'a"),
            ("use_it", "bool -> bool -> [b] int"),
            ("only", "bool -> int"),
        ],
    );
}
