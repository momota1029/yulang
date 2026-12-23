//! §3c.2. The same operation may originate inside a loop, in its
//! iterable, or in a callback protected by its caller.
use super::*;
use yu_core::effect::infer::Row;

#[test]
fn only_visible_control_is_consumed_in_both_spellings() {
    for src in [
        r#"our stop x = last
our protected xs f =
    for x in xs: f x
our visible xs (f: _ -> [loop] _) =
    for x in xs: f x
our a () = protected [1] stop
our b () = visible [1] stop
our catch_it (x:[loop] _) = catch x:
    loop::last(), _ -> 1
    _ -> 2
catch_it (a())
catch_it (b())"#,
        r#"our stop x = loop::last()
our protected xs f = loop::for_in xs f
our visible xs (f: _ -> [loop] _) = loop::for_in xs f
our a () = protected [1] stop
our b () = visible [1] stop
our catch_it (x:[loop] _) = catch x:
    loop::last(), _ -> 1
    _ -> 2
catch_it (a())
catch_it (b())"#,
    ] {
        check(
            src,
            &[
                ("stop", "any -> [loop] never"),
                (
                    "protected",
                    "'a -> ('b -> ['e] any) -> ['e] () where 'a: Fold(item = 'b)",
                ),
                (
                    "visible",
                    "'a -> ('b -> ['e[loop]] any) -> ['e] () where 'a: Fold(item = 'b)",
                ),
                ("a", "() -> [loop] ()"),
                ("b", "() -> ()"),
                ("catch_it", "any ['r[loop]] -> ['r] int"),
            ],
        );
        let script = compile(src);
        let schemes = script.schemes();
        let mut both = schemes[0]
            .1
            .activate(&[], &[Row::new()])
            .unwrap()
            .steps
            .remove(0);
        let mut hidden = both.iter().next().unwrap().clone();
        hidden.weight = vec![-1, 1];
        both.insert(hidden.clone());
        let apply = |i: usize| {
            schemes[i]
                .1
                .activate(std::slice::from_ref(&both), &[Row::new(), Row::new()])
                .unwrap()
                .steps
        };
        assert_eq!(apply(1), [Row::new(), both.clone()]);
        assert_eq!(apply(2), [Row::new(), Row::from([hidden])]);
        assert_eq!(script.run(&mut Vec::new(), 128).unwrap(), ["1", "2"]);
    }
}

#[test]
fn iterable_runs_before_control_is_installed() {
    let src = r#"our src () = if true: last else: [1]
our go () =
    for x in src(): ()
catch go():
    loop::last(), _ -> 1
    _ -> 2"#;
    check(
        src,
        &[("src", "() -> [loop] array int"), ("go", "() -> [loop] ()")],
    );
    assert_eq!(compile(src).run(&mut Vec::new(), 32).unwrap(), ["1"]);
}

#[test]
fn indented_callback_checks_each_statement_and_keeps_the_final_call_outside() {
    let src = r#"our visit xs = loop::for_in xs: \x ->
    my b = x
    if b: last
visit [true,false]"#;
    check(
        src,
        &[("visit", "'a -> () where 'a: Fold(item = ('b & bool))")],
    );
    assert_eq!(compile(src).run(&mut Vec::new(), 32).unwrap(), ["()"]);
    for src in [
        r#"my go () =
    my $n = 0
    my step = \x ->
        &n = $n + 1
        if $n < 5: redo
        if x == 2: next
        if x == 4: last
    loop::for_in (1..5) step
    $n
go()"#,
        r#"my go () =
    my $n = 0
    loop::for_in (1..5): \x ->
        &n = $n + 1
        if $n < 5: redo
        if x == 2: next
        if x == 4: last
    $n
go()"#,
    ] {
        assert_eq!(compile(src).run(&mut Vec::new(), 32).unwrap(), ["8"]);
    }
}

#[test]
fn local_step_captures_its_counter_across_restarts() {
    for src in [
        r#"my go () =
    my $n = 0
    my step x =
        &n = $n + 1
        if $n < 5: redo
        if x == 2: next
        if x == 4: last
    loop::for_in (1..5) step
    $n
go()"#,
        r#"my go () =
    my $n = 0
    my step x =
        &n = $n + 1
        if $n < 5: redo
        if x == 2: next
        if x == 4: last
    for i in 1..5: step i
    $n
go()"#,
    ] {
        assert_eq!(compile(src).run(&mut Vec::new(), 32).unwrap(), ["8"]);
    }
}

#[test]
fn redo_restarts_the_same_item_with_updated_state_without_recursion() {
    for src in [
        r#"my $n = 0
my run x =
    &n = $n + 1
    if $n < 10000: loop::redo()
    if x == 2: loop::next()
    if x == 4: loop::last()
    say x
loop::for_in (1..5) run
$n"#,
        r#"my $n = 0
my run x =
    &n = $n + 1
    if $n < 10000: redo
    if x == 2: next
    if x == 4: last
    say x
for i in 1..5: run i
$n"#,
    ] {
        let mut stdout = Vec::new();
        assert_eq!(compile(src).run(&mut stdout, 32).unwrap(), ["()", "10003"]);
        assert_eq!(stdout, b"1\n3\n");
    }
}

#[test]
fn user_arms_can_intercept_control_and_multi_shot_visits_the_suffix() {
    let mut output = Vec::new();
    compile(
        r#"for i in 1..4:
    catch (if i==2: last else: ()):
        loop::last(), _ -> say 9
        _ -> say i"#,
    )
    .run(&mut output, 128)
    .unwrap();
    assert_eq!(output, b"1\n9\n3\n4\n");
    let mut output = Vec::new();
    let roots = compile(
        r#"our go () =
    for i in 1..2:
        if nondet::branch(): next
        if i == 2: last
        say i
    3
go().list"#,
    )
    .run(&mut output, 128)
    .unwrap();
    assert_eq!(roots, ["[3, 3, 3, 3]"]);
    assert_eq!(output, b"1\n");
}

#[test]
fn nullfix_alone_loads_the_standard_operation_and_open_ranges_have_a_row() {
    check("our halt () = last", &[("halt", "() -> [loop] never")]);
    let src = r#"our f () =
    for i in 0..:
        if i == 4: last
f()"#;
    check(src, &[("f", "() -> ()")]);
    assert_eq!(compile(src).run(&mut Vec::new(), 32).unwrap(), ["()"]);
}

#[test]
fn nested_unbounded_loops_and_labelled_jumps_keep_distinct_exit_targets() {
    for (src, expected) in [
        (
            r#"say: sub:
    for x in 0..:
        for y in 0..:
            if y == 3: last
        if x == 7: return x + 1
    0"#,
            "8\n",
        ),
        (
            r#"my $once = true
for 'outer i in 1..4:
    for j in 0..3:
        if i == 2: next 'outer
        if i == 3: 'outer.last
        say j
        if $once:
            &once = false
            'outer.redo
        last
    say i
say 9"#,
            "0\n0\n1\n9\n",
        ),
    ] {
        let mut output = Vec::new();
        compile(src).run(&mut output, 32).unwrap();
        assert_eq!(String::from_utf8(output).unwrap(), expected);
    }
}

#[test]
fn an_empty_reference_uses_its_solved_row_shape_before_the_loop() {
    let src = r#"our pairs (xs: list int) =
    my $v = []
    for x in xs:
        &v = $v + [(x, true)]
    $v
(pairs [], pairs [1,2,3])"#;
    check(src, &[("pairs", "list int -> list (int, bool)")]);
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["([], [(1, true), (2, true), (3, true)])"]
    );
}

#[test]
fn local_column_plans_share_one_center_across_writes() {
    let src = r#"our run x =
    my pairs t = {my empty=[]; my $v=empty; &v=[(t,())]; $v}
    pairs x
run 1"#;
    check(src, &[("run", "'a -> array ('a, ())")]);
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["[(1, ())]"]
    );
    let bad = src.replace("&v=[(t,())]", "&v=[(t,())]; &v=[1]");
    assert!(
        Prelude::standard()
            .unwrap()
            .compile_script(bad.into())
            .is_err()
    );
}

// Y2's control_flow_io fixture uses a one-shot fake for_in with 0.
// Use a real Fold source here, as in its embedded-std playground case.
const WALK: &str = r#"pub g h = sub:
    for i in 0..3:
        h i
    return 1
"#;
const WALK_TYPE: (&str, &str) = ("g", "(int -> ['e] any) -> ['e] int");

#[test]
fn callback_return_is_visible_only_beyond_the_walkers_boundary() {
    let src = format!(
        r#"{WALK}
our relay x =
    my n = g \i -> if i == 0: sub::return x
    n
our run x = sub: relay x
run true
run "stopped""#
    );
    check(
        &src,
        &[
            WALK_TYPE,
            ("relay", "'a -> [sub 'a] int"),
            ("run", "'a -> ('a | int)"),
        ],
    );
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 128).unwrap(),
        ["true", "\"stopped\""]
    );
    let bad = format!(
        r#"{WALK}
our bad (): int = sub:
    my n = g \i -> if true: return false
    n"#
    );
    assert!(
        Prelude::standard()
            .unwrap()
            .compile_script(bad.into())
            .is_err()
    );
}

#[test]
fn callback_return_skips_printing_but_preserves_the_fallthrough_effect() {
    let src = format!(
        r#"{WALK}
our run stop = sub:
    my n = g \i -> if stop: return i
    println n.show
    2
run true
run false"#
    );
    check(&src, &[WALK_TYPE, ("run", "bool -> [out] int")]);
    let mut out = Vec::new();
    assert_eq!(compile(&src).run(&mut out, 128).unwrap(), ["0", "2"]);
    assert_eq!(out, b"1\n");
}

#[test]
fn callback_return_payload_reaches_the_public_value_type() {
    let src = format!(
        r#"{WALK}
pub run = sub:
    my b = g \i -> if true: return i
    b
run"#
    );
    let (script, types) = Prelude::standard()
        .unwrap()
        .inspect_script(src.into())
        .unwrap();
    assert_eq!(
        types,
        [
            (WALK_TYPE.0.into(), Some(WALK_TYPE.1.into())),
            ("run".into(), Some("int".into())),
        ]
    );
    assert_eq!(script.run(&mut Vec::new(), 128).unwrap(), ["0"]);
}

#[test]
fn callback_return_respects_permissions_across_forwarding() {
    let src = r#"my visible (f: _ -> [_] _) = sub: { f 1; false }
my forward f = visible f
my stop i = return i
our direct () = sub: { visible stop; 10 }
our hidden () = sub: { forward stop; 10 }
our inner () = visible (\i -> return i)
direct()
hidden()
inner()"#;
    check(
        src,
        &[
            ("direct", "() -> int"),
            ("hidden", "() -> int"),
            ("inner", "() -> int | bool"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["10", "1", "1"]
    );
}

#[test]
fn bare_return_sends_unit_without_running_the_next_statement() {
    let template = r#"pub stop() = sub:
    RETURN -- before a sibling
    say "wrong"
    ()
pub after() = sub:
    say "before"
    RETURN
    say "wrong"
    ()
pub nested() = sub:
    sub:
        RETURN
        say "wrong"
        ()
    say "outer"
    ()
pub braced() = sub: {
    RETURN
    say "wrong"
    ()
}
pub terminal() = sub: RETURN
pub deep(): int = sub:
    return
        42
(stop(), after(), nested(), braced(), terminal(), deep())"#;
    for spelling in ["return", "return ()", "return()"] {
        let src = template.replace("RETURN", spelling);
        check(
            &src,
            &[
                ("stop", "() -> [out] ()"),
                ("after", "() -> [out] ()"),
                ("nested", "() -> [out] ()"),
                ("braced", "() -> [out] ()"),
                ("terminal", "() -> ()"),
                ("deep", "() -> int"),
            ],
        );
        let mut stdout = Vec::new();
        assert_eq!(
            compile(&src).run(&mut stdout, 128).unwrap(),
            ["((), (), (), (), (), 42)"],
            "{src}",
        );
        assert_eq!(stdout, b"before\nouter\n", "{src}");
    }
}

#[test]
fn scalar_case_returns_from_the_callers_sub_without_losing_its_pattern_scope() {
    let program = r#"pub pick(n:int) = sub:
    case n:
        0 if true -> RETURN
        1 -> (RETURN)
        _ -> ()
    say "fallthrough"
    ()
(pick(0),pick(1),pick(2))"#;
    for spelling in ["return", "return ()"] {
        let source = program.replace("RETURN", spelling);
        check(&source, &[("pick", "int -> [out] ()")]);
        let mut out = Vec::new();
        assert_eq!(
            compile(&source).run(&mut out, 128).unwrap(),
            ["((), (), ())"]
        );
        assert_eq!(out, b"fallthrough\n");
    }
    for (body, other) in [
        ("1 + return", "0"),
        ("return + 1", "0"),
        ("not return", "false"),
    ] {
        let src = format!(
            "sub:\n    case 1:\n        1 -> {body}\n        _ -> {other}\n    say \"wrong\"\n    ()"
        );
        let mut out = Vec::new();
        assert_eq!(compile(&src).run(&mut out, 64).unwrap(), ["()"]);
        assert!(out.is_empty());
    }
    for spelling in ["return", "return ()", "(return)"] {
        for (condition, expected) in [("true", ""), ("false", "after\n")] {
            let src = format!("sub: {{ if {condition}: {spelling} else: (); say \"after\"; () }}");
            let mut out = Vec::new();
            assert_eq!(compile(&src).run(&mut out, 64).unwrap(), ["()"]);
            assert_eq!(out, expected.as_bytes());
        }
    }
    let prelude = Prelude::standard().unwrap();
    let failure = |s: &str| {
        prelude
            .compile_script(s.to_string().into())
            .err()
            .unwrap()
            .cause
    };
    assert!(matches!(
        failure("case 1:\n    1 -> return\n    _ -> ()"),
        Cause::Unhandled(_)
    ));
    assert!(
        matches!(failure("case 1:\n    1 -> missing\n    _ -> ()"), Cause::Unknown(n) if n == "missing")
    );
    assert!(
        matches!(failure("case 1:\n    1 -> return: 42\n    _ -> ()"), Cause::Unknown(n) if n == "return")
    );
    for source in [
        "case 42:\n    return -> return",
        "my return = 42\ncase 1:\n    1 -> return\n    _ -> 0",
    ] {
        assert_eq!(compile(source).run(&mut Vec::new(), 64).unwrap(), ["42"]);
    }
}

#[test]
fn bare_return_uses_the_existing_exit_identity_and_allows_lexical_shadowing() {
    for spelling in ["return", "return ()", "return()"] {
        let src =
            format!("pub bail() = {spelling}\npub result() = sub:\n    bail()\n    ()\nresult()");
        check(
            &src,
            &[("bail", "() -> [sub ()] never"), ("result", "() -> ()")],
        );
        assert_eq!(compile(&src).run(&mut Vec::new(), 64).unwrap(), ["()"]);
    }

    let empty = Prelude::load("".into()).unwrap();
    let bare = empty.compile_script("return".into()).err().unwrap();
    let unbound = empty.compile_script("unbound".into()).err().unwrap();
    assert_eq!(
        std::mem::discriminant(&bare.cause),
        std::mem::discriminant(&unbound.cause)
    );
    assert!(!matches!(bare.cause, Cause::Unhandled(_)));
    let prelude = Prelude::standard().unwrap();
    for prefix in ["", "type meter = int\n"] {
        let exits = ["return", "return ()", "return()"].map(|spelling| {
            let source = format!("{prefix}{spelling}");
            prelude.compile_script(source.into()).err().unwrap()
        });
        let bare = &exits[0];
        assert!(matches!(bare.cause, Cause::Unhandled(_)));
        assert_eq!(bare.range, prefix.len()..prefix.len() + "return".len());
        for explicit in &exits[1..] {
            assert_eq!(bare.cause, explicit.cause);
            assert_eq!(bare.range, explicit.range);
        }
    }

    for (src, root) in [
        ("my return = 42\nreturn", "42"),
        ("my return = 42\ntype meter = int\nreturn", "42"),
        (
            "my return(x:int) = x + 1\nmy local = return\nlocal(42)",
            "43",
        ),
        (
            "mod utility:\n    pub return(x:int) = x+1\nutility::return(42)",
            "43",
        ),
        ("my return(x:int) = x + 1\nsub: return(42)", "42"),
        (
            "mod utility:\n    pub struct return {}\n    pub value() = return\nutility::value()",
            "return { }",
        ),
    ] {
        assert_eq!(compile(src).run(&mut Vec::new(), 64).unwrap(), [root]);
    }
    let labeled = "sub 'done:\n    return 'done 42\n    0";
    assert_eq!(compile(labeled).run(&mut Vec::new(), 64).unwrap(), ["42"]);
}

#[test]
fn bare_return_respects_parameters_and_forward_value_bindings() {
    for src in [
        "pub f(return:int):int = return\nf 42",
        "my f x = {my return = x+1; return}\nf 41",
    ] {
        assert_eq!(compile(src).run(&mut Vec::new(), 64).unwrap(), ["42"]);
    }
    let prelude = Prelude::standard().unwrap();
    for body in ["my f x = return", "my f x = g x\nmy g x = return"] {
        let ready = format!("{body}\nmy return = 40+2\nf 0");
        assert_eq!(compile(&ready).run(&mut Vec::new(), 64).unwrap(), ["42"]);

        let unready = format!("{body}\nf 0\nmy return = 40+2");
        let error = prelude.compile_script(unready.into()).err().unwrap();
        assert_eq!(error.cause, Cause::BeforeInitialization("return".into()));
        let usage = body.find("return").unwrap();
        assert_eq!(error.range, usage..usage + "return".len());
    }
}

#[test]
fn explicit_touching_return_keeps_its_operand_shape_and_effects() {
    for (src, root, output) in [
        ("sub: return()", "()", ""),
        ("sub: return(42)", "42", ""),
        ("sub: return(42) + 1", "43", ""),
        ("sub: return(42,)", "(42,)", ""),
        ("sub: return(1,2)", "(1, 2)", ""),
        ("sub: return((1,2))", "(1, 2)", ""),
        (r#"sub: return{say "yes"; 42}"#, "42", "yes\n"),
    ] {
        let mut stdout = Vec::new();
        assert_eq!(compile(src).run(&mut stdout, 64).unwrap(), [root]);
        assert_eq!(stdout, output.as_bytes(), "{src}");
    }
    let prelude = Prelude::standard().unwrap();
    let bare_colon = prelude
        .compile_script("sub: return: 42".into())
        .err()
        .unwrap();
    assert_eq!(bare_colon.cause, Cause::Unknown("return".into()));
    assert_eq!(bare_colon.range, 5..11);
}

#[test]
fn local_functions_capture_values_whose_spelling_is_a_nullfix_operator() {
    for name in ["next", "last", "redo"] {
        let src = format!(
            r#"my reduce m =
    my {name} xs _ = xs
    my summarize xs = (0..<1).fold xs {name}
    m.map summarize
my transform m =
    my {name} xs = xs+2
    my summarize xs = {name} xs
    m.map summarize
my parameter {name} m =
    my summarize xs = {name} xs
    m.map summarize
my offset m =
    my {name} = 5
    my summarize xs = {name}+xs
    m.map summarize
reduce [1]
transform [1,2]
parameter (\x -> x+3) [1]
offset [1]
for i in 1..3:
    if i == 2: next
    say i"#
        );
        let mut out = Vec::new();
        assert_eq!(
            compile(&src).run(&mut out, 512).unwrap(),
            ["[1]", "[3, 4]", "[4]", "[6]", "()"],
            "{name}"
        );
        assert_eq!(out, b"1\n3\n");
    }
}
