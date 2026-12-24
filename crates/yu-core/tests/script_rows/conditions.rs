//! §3.6, §5.9. Evaluation and inference use the same condition boundary.
use super::*;

#[test]
fn optional_guards_have_one_outer_constructor_per_expression() {
    let src = "our before b x = if b: x
our after b x = x if b
our nested a b x = x if a if b
our read b = case before b 7: nil -> 0, just x -> x
before true (1,true)
before false [1]
after true [1,2]
nested false true 4
nested false false 4
nested true true 4
read false
read true";
    check(
        src,
        &[
            ("before", "bool -> 'a -> opt 'a"),
            ("after", "bool -> 'a -> opt 'a"),
            ("nested", "bool -> bool -> 'a -> opt (opt 'a)"),
            ("read", "bool -> int"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        [
            "opt::just (1, true)",
            "opt::nil",
            "opt::just [1, 2]",
            "opt::just opt::nil",
            "opt::nil",
            "opt::just(opt::just 4)",
            "0",
            "7"
        ]
    );
}

#[test]
fn elsif_shares_a_single_fallback_and_takes_the_first_match() {
    let src = "our f x a b = if a: x elsif b: 7
our g x a b = if a: x elsif b: 7 else: 2
f true true true
f true false true
f true false false
g true true true
g true false true
g true false false";
    check(
        src,
        &[
            ("f", "'a -> bool -> bool -> opt ('a | int)"),
            ("g", "'a -> bool -> bool -> ('a | int)"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        [
            "opt::just true",
            "opt::just 7",
            "opt::nil",
            "true",
            "7",
            "2"
        ]
    );
}

#[test]
fn a_postfix_condition_precedes_the_entire_body_and_skips_later_tests() {
    let src = "my nil = 8
my just v = 5
say: 1 + 2 if true
say: 4 if false
if ({say 1; true}): ({say 2; 7}) elsif ({say 3; true}): 4
if false: builtin::abort \"skipped\"
my f b = sub: {return 2 if b; 5}
f true
f false";
    let code = compile(src);
    for _ in 0..2 {
        let mut writes = Vec::new();
        assert_eq!(
            code.run(&mut writes, 128).unwrap(),
            [
                "opt::just ()",
                "opt::nil",
                "opt::just 7",
                "opt::nil",
                "2",
                "5"
            ]
        );
        assert_eq!(writes, b"3\n1\n2\n");
    }
}

#[test]
fn optional_guards_keep_the_body_row_and_check_every_arm() {
    let src = "act check:
    our go: () -> bool
act other:
    our get: () -> int
our run pred body = body() if pred()
our pick () = other::get() if check::go()
catch pick():
    check::go(), k -> opt::nil
    other::get(), k -> opt::just 4";
    check(
        src,
        &[
            (
                "run",
                "(() -> ['e] bool) -> (() -> ['e1] 'a) -> ['e, 'e1] opt 'a",
            ),
            ("pick", "() -> [check, other] opt int"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["opt::nil"]
    );
    for src in [
        "our bad x = x if 1",
        "our bad x = if true: x elsif 4: 0",
        "our bad (x:bool):opt int = if false: x",
    ] {
        let err = Prelude::standard()
            .unwrap()
            .compile_script(src.into())
            .err()
            .expect(src);
        assert_eq!(err.cause, Cause::InconsistentTypes, "{src}");
    }
}

#[test]
fn only_condition_boundaries_remove_visible_junctions() {
    let src = "our raw () = case junction::or(): true -> true, false -> false
our bare () = if true: raw() else: false
our a () = true and raw()
our b () = false or raw()
our c () = not raw()
our d () = 23 if raw()
our e () = if false: 0 elsif raw(): 1
our f () = if raw(): raw() else: false
a()
b()
c()
d()
e()";
    check(
        src,
        &[
            ("raw", "() -> [junction] bool"),
            ("bare", "() -> [junction] bool"),
            ("a", "() -> bool"),
            ("b", "() -> bool"),
            ("c", "() -> bool"),
            ("d", "() -> opt int"),
            ("e", "() -> opt int"),
            ("f", "() -> [junction] bool"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["true", "true", "false", "opt::just 23", "opt::just 1"]
    );
}

#[test]
fn only_a_permitted_callback_enters_the_inner_test() {
    for (param, latent, result, answer) in [
        ("f", "'e", "[junction] ", "7"),
        ("(f: () -> [junction] bool)", "'e[junction]", "", "8"),
        ("(f: () -> [_] bool)", "'e[_]", "", "8"),
    ] {
        let src = format!(
            "our inner {param} = if f(): false else: true
our choose () = junction::or()
our via () = inner choose
if via(): 7 else: 8"
        );
        check(
            &src,
            &[
                ("inner", &format!("(() -> [{latent}] bool) -> ['e] bool")),
                ("choose", "() -> [junction] bool"),
                ("via", &format!("() -> {result}bool")),
            ],
        );
        assert_eq!(compile(&src).run(&mut Vec::new(), 128).unwrap(), [answer]);
    }
    let hidden = "our inner f = if f(): false else: true
our choose () = junction::or()
inner choose";
    let err = Prelude::standard()
        .unwrap()
        .compile_script(hidden.into())
        .err()
        .unwrap();
    assert!(matches!(err.cause, Cause::Unhandled(_)));
    let caught = "our inner f = if f(): false else: true
our choose () = junction::or()
our via () = inner choose
if via(): 7 else: 8
catch via(): junction::or(), k -> k false";
    assert_eq!(
        compile(caught).run(&mut Vec::new(), 128).unwrap(),
        ["7", "true"]
    );
}

#[test]
fn explicit_handler_and_dot_supply_the_same_residual_as_a_guard() {
    let src = "our drive (x:[junction] bool) = junction::junction x
our dot (x:[junction] bool) = x.junction
our test (x:[junction] bool) = if x: 7
our send () = test (junction::or())
our finish () = test (junction::ret false)
drive (junction::or())
dot (junction::and())
send()
finish()";
    check(
        src,
        &[
            ("drive", "bool [junction, 'r] -> ['r] bool"),
            ("dot", "bool [junction, 'r] -> ['r] bool"),
            ("test", "bool [junction, 'r] -> ['r] opt int"),
            ("send", "() -> opt int"),
            ("finish", "() -> opt int"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["true", "false", "opt::just 7", "opt::nil"]
    );
}

#[test]
fn a_distinct_family_named_junction_remains_an_ordinary_effect() {
    let src = "act junction:
    our or: () -> bool
our shadow () = if junction::or(): 2 else: 3
catch shadow(): junction::or(), k -> k false
if any [true]: 1 else: 0";
    check(src, &[("shadow", "() -> [junction] int")]);
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["3", "1"]);
}

#[test]
fn fold_items_keep_their_domain_even_when_the_result_is_constant() {
    let src = "our pick xs = any xs
our test xs = any xs == 2
our has xs = if test xs: 7
our both xs = if any xs == 2: all xs
our some xs = (any xs) and (all xs)
our use_one () = has [1,2]
our use_two () = has (3..5)
our exact () = has [3.0,2.0]
use_one()
use_two()
exact()
some [true,false]";
    check(
        src,
        &[
            ("pick", "'a -> [junction] 'b where 'a: Fold(item = 'b)"),
            (
                "test",
                "'a -> [junction] bool where 'a: Fold(item = ('b & float))",
            ),
            ("has", "'a -> opt int where 'a: Fold(item = ('b & float))"),
            (
                "both",
                "'a -> [junction] opt 'b where 'a: Fold(item = ('b & float))",
            ),
            ("some", "'a -> bool where 'a: Fold(item = ('b & bool))"),
            ("use_one", "() -> opt int"),
            ("use_two", "() -> opt int"),
            ("exact", "() -> opt int"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["opt::just 7", "opt::nil", "opt::just 7", "false"]
    );
    let disjoint = "'a -> opt int where 'a: Fold(item = ('b & never))";
    check(
        "our first xs = if any xs: 1 elsif any xs == 1: 2
our second xs = if any xs == 1: 2 elsif any xs: 1",
        &[("first", disjoint), ("second", disjoint)],
    );
    for bad in [
        "our f xs = if any xs == 2: 7 else: 0
our bad () = f [true]",
        "our have xs = if any xs: 7 else: 0
our lifted xs = have xs
our bad () = lifted [1]",
    ] {
        let err = Prelude::standard()
            .unwrap()
            .compile_script(bad.into())
            .err()
            .unwrap();
        assert_eq!(err.cause, Cause::InconsistentTypes);
    }
}

#[test]
fn negative_and_positive_weights_survive_the_same_guard_and_handler() {
    use yu_core::effect::infer::Row;
    let src = "act other:
    our ask: () -> bool
our use_arg (x:[junction] bool) = 7 if x
our use_dot (x:[junction] bool) = x.junction
our hide f = if f(): 7
our allow (f: () -> [junction] bool) = if f(): 7
our a () = junction::or()
our b () = junction::and()
our c () = junction::ret false
our d () = other::ask()";
    let script = compile(src);
    let schemes = script.schemes();
    assert_eq!(schemes.len(), 8);
    let mut incoming = Row::new();
    let mut kept = Row::new();
    for (name, scheme) in &schemes[4..] {
        let row = scheme.activate(&[], &[Row::new()]).unwrap().steps.remove(0);
        assert_eq!(row.len(), 1);
        let mut m = row.into_iter().next().unwrap();
        incoming.insert(m.clone());
        if name == "d" {
            kept.insert(m.clone());
        }
        for balance in [[-1, 1], [0, -2], [2, 0]] {
            m.weight = balance.into();
            kept.insert(m.clone());
            incoming.insert(m.clone());
        }
    }
    for (_, scheme) in &schemes[..2] {
        let active = scheme
            .activate(&[], std::slice::from_ref(&incoming))
            .unwrap();
        assert_eq!(active.steps[0], kept);
    }
    for (index, expected) in [(2, &incoming), (3, &kept)] {
        let active = schemes[index]
            .1
            .activate(std::slice::from_ref(&incoming), &[Row::new()])
            .unwrap();
        assert_eq!(&active.steps[0], expected);
    }
}

#[test]
fn a_recursive_predicate_returns_to_its_active_condition() {
    let source = r#"enum shape = leaf int | fork shape shape
use shape::*
my valid (t:shape):bool =
    case t:
        leaf n -> n > 0
        fork l r ->
            valid l and valid r
my check_tree t = if valid t: 1 else: 0
say: check_tree (fork (leaf 1) (leaf 2))
say: check_tree (fork (leaf 0) (leaf 2))"#;
    let mut out = Vec::new();
    compile(source).run(&mut out, 128).unwrap();
    assert_eq!(out, b"1\n0\n");
}
