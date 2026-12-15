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
        &[("src", "() -> [loop] list int"), ("go", "() -> [loop] ()")],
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
    check(src, &[("run", "'a -> list ('a, ())")]);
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
