//! §3c. Control labels identify a particular active delimiter.
//! A recursive case, by contrast, takes a new argument at each call.
use super::*;

#[path = "control/windows.rs"]
mod windows;

#[test]
fn linear_quotients_and_remainders_transfer_without_saving_the_generator() {
    let t = check(
        r#"act feed:
    our give: int -> ()
my items n =
    for i in 0..<n: feed::give (i*3-5)
my fold(x: [feed] _, s: int) = catch x:
    feed::give v, k -> fold(k (), std::int::mod (s+v*v) 100003)
    _ -> s
say: fold (items 1024) 0"#,
        &format!(
            "{}\n",
            (0i64..1024).fold(0, |s, i| (s + (i * 3 - 5).pow(2)) % 100003)
        ),
    );
    assert_eq!((t.in_place, t.captures), (1024, 0));
    let t = check(
        r#"act get:
    our next: () -> int
my step(action: [get] _) n = catch action:
    get::next(), k -> step(k (std::int::div n 3), std::int::mod (n-9) 13)
    v -> (v,n)
my collect () = (get::next(),get::next(),get::next())
say: step (collect ()) (-10)"#,
        "((-3, -2, 0), -11)\n",
    );
    assert_eq!((t.in_place, t.captures), (3, 0));
}

#[test]
fn failed_integer_primitive_retries_the_real_arm_after_previous_responses() {
    let source = r#"act feed:
    our give: int -> ()
my items n =
    for i in 0..<n: feed::give i
my fold(x: [feed] _, s: int) = catch x:
    feed::give v, k -> fold(k (), std::int::mod (s+v) (8-v))
    _ -> s
say: fold (items 12) 0"#;
    let p = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(source.into(), None)
        .unwrap();
    let error = RuntimeError::Abort("division by zero".into());
    assert_eq!(p.run(1024).unwrap_err(), error);
    assert_eq!(p.observe(1024).unwrap_err(), error);
}

#[test]
fn non_label_sigils_start_case_and_catch_subjects() {
    check(
        include_str!("../fixtures/sigil-scrutinees.yu"),
        "42\n42\n42\n42\n1\n7\n",
    );
}

#[test]
fn empty_literals_remain_empty_after_their_first_use() {
    check(
        r#"my start: list int = []
my a = start + [1]
my b = start + [2]
say start
say a
say b
say: start.map \i -> i + 1
say: [..1..6].map \i -> i * i
say: [..1..4].map \i -> if i == 3: [i] else: []"#,
        "[]\n[1]\n[2]\n[]\n[1, 4, 9, 16, 25, 36]\n[[], [], [3], []]\n",
    );
}

#[test]
fn resuming_a_map_before_and_after_its_first_push_splits_the_output() {
    check(
        r#"act dice:
    our side: () -> int
my both(x:[dice] _) = catch x:
    dice::side(), k -> both(k 3) + both(k 7)
    v -> v
my values = both: [1,2].map \i -> i + dice::side()
say values"#,
        "[4, 5, 4, 9, 8, 5, 8, 9]\n",
    );
}

#[test]
fn named_unit_is_scoped_across_a_labeled_restart() {
    let src = include_str!("../fixtures/labeled-unit-binding.yu");
    check(
        &src.replace("\nidentity()\nresult()", "\nsay: identity()\nsay: result()"),
        "()\n()\n()\n(42, 41)\n",
    );
}

#[test]
fn restoring_a_cut_keeps_the_address_of_the_outer_sub() {
    let t = check(
        r#"act ask:
    our pick: () -> bool
my both (x: [ask] _) = catch x:
    ask::pick(), k -> k true + k false
say: both (sub 'outer:
    sub 'inner:
        if ask::pick(): 'outer.return 8
        2
    7)"#,
        "15\n",
    );
    assert_eq!(t.resumes, 2);
    assert_eq!(t.requests, 2);
}

#[test]
fn the_actual_flow_source_restarts_the_current_step_in_constant_space() {
    let t = check(
        r#"my $n = 0
my run x =
    &n = $n + 1
    if $n < 10000: loop::redo()
    if x == 2: loop::next()
    if x == 4: loop::last()
    say x
loop::for_in (1..5) run
say: $n"#,
        "1\n3\n10003\n",
    );
    assert_eq!(t.requests, 10001);
    assert!(t.max_returns < 10);
    assert!(t.max_marks < 10);
}

#[test]
fn case_recursion_charges_each_entry_even_without_a_return_frame() {
    let lib = Prelude::standard().unwrap();
    for (src, limit, answer, returns) in [
        (
            "say: case 'n 2000: 0 | 1 -> 42, x -> 'n.again (x-1)",
            2001,
            "42\n",
            1,
        ),
        (
            "say: case 'sum 30: 0 -> 0, x -> x + 'sum.again (x-1)",
            32,
            "465\n",
            31,
        ),
    ] {
        let (script, program) = lib.compile_cps_at(src.into(), None).unwrap();
        let mut bytes = Vec::new();
        assert!(matches!(
            script.run_with_host(&mut bytes, limit - 1, Host::Preview),
            Err(yu_core::effect::nominal::syntax::script::RunError::Timeout)
        ));
        assert_eq!(program.run(limit - 1), Err(RuntimeError::Depth));
        script
            .run_with_host(&mut bytes, limit, Host::Preview)
            .unwrap();
        let (out, stats) = program.observe(limit).unwrap();
        assert_eq!(bytes, answer.as_bytes());
        assert_eq!(out, bytes);
        assert_eq!(stats.max_returns, returns);
    }
}

#[test]
fn a_label_targets_its_own_installation_even_when_shadowed() {
    check(
        r##"say: sub 'outer: { sub 'inner: 'outer.return 31; 32 }
say: sub 'outer: { sub 'inner: return 'outer 20 + 3; 32 }
say: sub \'done -> 'done.return 44
say: sub \('done) -> 'done.return 45
say: sub 'done: { sub 'done: 'done.return 1; 46 }"##,
        "31\n23\n44\n45\n46\n",
    );
}

#[test]
fn a_captured_label_crosses_a_nested_sub() {
    check(
        r##"my run n= sub 'ok: { my done x='ok.return x; sub: done n; 0 }
say: run 45"##,
        "45\n",
    );
}

#[test]
fn a_label_remains_a_value_when_aliased() {
    check(
        r##"say: sub 'done: {my exit = 'done; sub: exit.return 3; 5}"##,
        "3\n",
    );
}

#[test]
fn a_pure_recursive_call_returns_to_the_same_loop_iteration() {
    let src = r"my walk(n:int,x:int):int =
    if n == 0: x
    else: walk(n-1,x) + 2
my sum initial =
    my $t = initial
    for i in -64..<80: &t = $t + walk(2,i)
    $t
say: sum 3";
    // sum(-64..79) = 1080, plus four per iteration and the initial 3.
    check(src, "1659\n");
    check(
        r"my walk n x = if n == 0: x else: 2 + walk (n-1) x
my $t = 0
for i in [1,2,3,4]:
    if i == 2: next
    &t += walk 3 i
    if i == 3: last
say $t",
        "16\n",
    );
}

#[test]
fn loop_labels_select_redo_next_and_last_without_rolling_back_state() {
    check(
        r##"my $n=0
for 'outer i in 1..4:
    for j in 0..3:
        if i == 2: next 'outer
        if i == 3: 'outer.last
        say j
        if $n<1:
            &n=1
            'outer.redo
        last
    say i
say 9"##,
        "0\n0\n1\n9\n",
    );
}

#[test]
fn the_loop_method_applies_the_callbacks_grant() {
    check(
        r##"our stop x = loop::last()
our protected xs f = loop::for_in xs f
our visible xs (f: _ -> [loop] _) = loop::for_in xs f
our a () = protected [1] stop
our b () = visible [1] stop
our catch_it (x:[loop] _) = catch x:
    loop::last(), _ -> 1
    _ -> 2
say: catch_it (a())
say: catch_it (b())"##,
        "1\n2\n",
    );
}

#[test]
fn a_catch_inside_a_for_can_intercept_last() {
    check(
        r##"for i in 1..4:
    catch (if i==2: last else: ()):
        loop::last(), _ -> say 9
        _ -> say i"##,
        "1\n9\n3\n4\n",
    );
}

#[test]
fn a_labeled_unit_arm_reuses_the_captured_reference_on_restart() {
    let source = include_str!("../fixtures/labeled-unit-case.yu");
    check(
        &source.replace("\nresult()", "\nsay: result()"),
        "1\n2\n42\n",
    );
}

#[test]
fn again_accepts_the_operator_spelling() {
    check(r##"say: case 'n 10: 0 -> 3, x -> again 'n (x-1)"##, "3\n");
}

#[test]
fn a_dead_constructor_still_evaluates_its_arguments_across_a_cut() {
    check(
        r##"act ask:
    our get: () -> int
our count (x: [ask] _) = catch x:
    ask::get(), k -> count (k 1) + count (k 2)
    n -> n
say: count:
    for i in 1..2:
        if i == 2: [{say "before"; ask::get()}, {say "after"; i}]
    10"##,
        "before\nafter\nafter\n20\n",
    );
}

#[test]
fn each_exit_can_still_observe_a_live_constructor() {
    check(
        r##"act ask:
    our get: () -> int
my collect (x:[ask] _) = catch x:
    ask::get(), k -> {say: k 2; k 1}
    v -> v
say: collect:
    for i in 1..2:
        if i == 1: say "enter"
    if ask::get() == 1: 7"##,
        "enter\nnil\njust 7\n",
    );
}

#[test]
fn forward_reads_and_writes_still_publish_the_cell_at_its_declaration() {
    check(
        r##"our put() = &x = {say 8; 9}
our get() = $x
my $x = {say 0; 1}
say: get()
put()
say: get()"##,
        "0\n1\n8\n9\n",
    );
}

#[test]
fn the_next_cell_can_read_its_shadowed_initializer() {
    check(
        r##"my $x = 2
my $x = $x + 1
say: $x"##,
        "3\n",
    );
}

#[test]
fn an_arm_can_name_the_bundled_operation_before_the_first_send() {
    check(
        r##"my decide (x: [nondet] _) = catch x:
    nondet::branch(), k -> k true + k false
    v -> v
say: decide (if nondet::branch(): 3 else: 4)"##,
        "7\n",
    );
}

#[test]
fn a_private_fold_accumulator_does_not_copy_every_prefix() {
    let t = check(
        r#"my seed: list (int,int) = []
my xs = (0..<1000).fold seed (\acc i -> acc + [(i, i+1)])
say (builtin::length xs, xs[0], xs[999])"#,
        "(1000, (0, 1), (999, 1000))\n",
    );
    assert_eq!(t.copied_items, 0);
    assert!(t.reused_lists > 900);

    check(
        r#"my input = [5]
my ys = [6, 7].fold input (\rest x -> rest + [x])
say (input, ys)
say ([].fold input (\rest x -> rest + [x]))"#,
        "([5], [5, 6, 7])\n[5]\n",
    );
}

#[test]
fn reverse_folds_keep_the_seed_and_live_suffixes() {
    let report = check(
        r#"my fixed = [3,4]
my xs = (0..<1000).fold [7,8,9] (\acc _ -> fixed + acc)
say: (builtin::length xs, xs[0], xs[1999], xs[2000], fixed)"#,
        "(2003, 3, 4, 7, [3, 4])\n",
    );
    assert!(report.reused_lists > 900);
    assert_eq!(report.copied_items, 2000);
    check(
        r#"my seed = [7, 8, 9]
my ys = (0..<1000).fold seed (\acc i -> [i] + acc)
say: (builtin::length ys, ys[0], ys[999], ys[1000], seed)
my twice xs = xs + xs
my pair xs = ([1, 2] + xs, xs)
say: twice seed
say: pair seed
say: [4, 2].fold seed (\acc i -> [i, i+1] + acc)"#,
        "(1003, 999, 0, 7, [7, 8, 9])\n[7, 8, 9, 7, 8, 9]\n([1, 2, 7, 8, 9], [7, 8, 9])\n[2, 3, 4, 5, 7, 8, 9]\n",
    );
}

#[test]
fn a_fold_accumulator_can_suspend_before_the_first_replacement() {
    let t = check(
        r#"act coin:
    our toss: () -> bool
my both(x: [coin] _) = catch x:
    coin::toss(), k -> both(k true) + both(k false)
my step acc =
    my n = if coin::toss(): 2 else: 3
    \x -> acc+[x+n]
say:both:[7].fold [1] step"#,
        "[1, 9, 1, 10]\n",
    );
    assert_eq!(t.resumes, 2);
    let t = check(
        r#"act coin:
    our toss: () -> bool
my both(x: [coin] _) = catch x:
    coin::toss(), k -> both(k true) + both(k false)
my step acc x = [if coin::toss(): x else: x+1] + acc
say: both: [7].fold [1,2,3] step"#,
        "[7, 1, 2, 3, 8, 1, 2, 3]\n",
    );
    assert_eq!(t.resumes, 2);
}

#[test]
fn a_numeric_recurrence_can_read_a_closure_and_reuse_the_accumulator() {
    assert_eq!(
        check(
            r#"my eval start scale =
    (0..<6).fold start (\a i -> scale*a - (i/2.0))
say: eval 1.0 2.0"#,
            "35.5\n"
        )
        .reduced,
        6
    );
    assert_eq!(
        check(
            r#"my g s = (0..<5).fold 1 (\a i -> (a * 2 + i) * (a+s))
say: g 1"#,
            "2569127681320312\n"
        )
        .reduced,
        5
    );
    assert_eq!(
        check(
            r#"my sum factor = [2.0, 4.0, 0.0, 7.0].fold 1.0 (\a i -> a*factor + 1.0/i)
say: sum 3.0"#,
            "inf\n"
        )
        .reduced,
        4
    );
}

#[test]
fn a_checked_recurrence_commits_only_successful_steps() {
    let t = check(
        r#"my eval start factor =
    [2,3,4,5].fold start (\a i -> factor*a*i)
say: eval 10 3
say: eval 100000000000000000 2"#,
        "97200\n192000000000000000000\n",
    );
    assert_eq!(t.reduced, 6);
    assert_eq!(
        check(
            r#"my f s = (0..<4).fold 1 (\a i -> {say i; a+s*i})
say: f 3"#,
            "0\n1\n2\n3\n19\n"
        )
        .reduced,
        0
    );
}

#[test]
fn scalar_calls_check_the_selected_arm_and_all_result_slots() {
    let t = check(
        r#"my scale x = (0..<7).fold 2.0 (\a i -> if i > 3: a-x else: a*x)
say: scale 2.0"#,
        "26.0\n",
    );
    assert_eq!(t.reduced, 7);
    let t = check(
        r#"my turn c s x y = (c*x + s*y, c*y - s*x)
my (x,y) = turn 0.5 2.0 1.0 2.0
say (x,y)
say: turn 2 3 5 7"#,
        "(4.5, -1.0)\n(31, -1)\n",
    );
    assert_eq!((t.numeric_calls, t.tuple_windows), (2, 1));
    let t = check(
        r#"my f x =
    my step r = (r + x/r)*0.5
    my a = step 2.0
    step a
say: f 4.0"#,
        "2.0\n",
    );
    // The entry and both calls to its captured helper stay in words.
    assert_eq!((t.numeric_calls, t.nested_numeric, t.closures), (3, 2, 0));
    let t = check(
        r#"my choose (x: float) = if x > 0.0: x*2.0 else: 0.0-x
say (choose 3.0,choose (-9.0))"#,
        "(6.0, 9.0)\n",
    );
    assert_eq!(t.numeric_calls, 2);
}

#[test]
fn scalar_calls_keep_evaluated_actuals_through_overflow_and_repeated_resume() {
    check(
        r#"my twice x = (x+1)*2
my get() = {say "once"; 4611686018427387903}
say: twice(get())"#,
        "once\n9223372036854775808\n",
    );
    check(
        r#"my into_float(x: float) = x+0.5
say: into_float 9007199254740993"#,
        "9007199254740992.0\n",
    );
    let t = check(
        r#"act ask:
    our get: () -> int
my calc x = (x*2,x*x)
my test() =
    my (x,y) = calc(ask::get())
    x+y
say: catch test(): ask::get(), k -> k 3 + k 4"#,
        "39\n",
    );
    assert_eq!((t.resumes, t.numeric_calls, t.tuple_windows), (2, 2, 2));
}

#[test]
fn local_closures_keep_their_arity_only_in_the_defining_scope() {
    let t = check(
        r#"my outer n =
    my add x y = x + y + n
    my a = add 2 3
    my once = add 4
    my b = once 5
    (a,b)
say: outer 7"#,
        "(12, 16)\n",
    );
    // The private window can now keep "once" until its second
    // argument arrives. Only the two saturated calls enter add.
    assert_eq!((t.numeric_calls, t.nested_numeric), (3, 2));
    let out = check(
        r#"my outer n =
    my add x y = x+y+n
    add 4
my next f = f 5
say: next (outer 7)"#,
        "16\n",
    );
    assert_eq!(out.numeric_calls, 0);
    check(
        r#"my outer n =
    my f x y = x+y+n
    my a = f {say 1; 2} {say 3; 4}
    my f x = x+n
    (a,f 3)
say: outer 1"#,
        "1\n3\n(7, 4)\n",
    );
    check(
        r#"my outer n =
    my c = if n == 42:
        my f x y = n + x + y
        f 1 3
    else:
        my f x = n+x
        f 2
    c
say (outer 42,outer 1)"#,
        "(46, 3)\n",
    );
    let t = check(
        r#"act coin:
    our toss: () -> bool
my outer n =
    my f x y = n+x+y
    f {say 1; 1} (if coin::toss(): 2 else: 3)
say: catch outer 4: coin::toss(), k -> k true + k false"#,
        "1\n15\n",
    );
    assert_eq!((t.numeric_calls, t.resumes), (2, 2));
}

#[test]
fn nested_calls_keep_outer_captures_and_commit_no_failed_call() {
    let t = check(
        r#"my calc a =
    my scale x =
        my more y = x+y
        more 2 + more 6
    my add x = x + a
    add (scale 3) + add (scale 5)
say: calc 10"#,
        "52\n",
    );
    // scale twice with two calls to more each time, and two calls to add.
    assert_eq!((t.nested_numeric, t.closures), (8, 0));
    check(
        r#"my square x = x*x
my vert x = square (x+1) + square (x-1)
my start() = {say "start"; 5000000000}
say: vert(start())"#,
        "start\n50000000000000000002\n",
    );
    check(
        r#"my print_once x = {say x; x}
my square x = x*x
my f x = if x>2: square x else: print_once x
say: f 3
say: f 1"#,
        "9\n1\n1\n",
    );
    let t = check(
        r#"my next n = n+1
my fold k = (0..<3).fold k (\a i -> next(i+a))
say: fold 5"#,
        "11\n",
    );
    assert_eq!((t.reduced, t.nested_numeric), (3, 3));
}

#[test]
fn numbered_arithmetic_is_guarded_by_the_actual_representation() {
    let t = check(
        r#"my blend x y = (x + y, x - y, x*y, x/y)
say: blend 7.0 2.0
say: blend 7 2
say: blend 0.0 0.0
say: blend (-0.0) 3.0"#,
        "(9.0, 5.0, 14.0, 3.5)\n(9, 5, 14, 7/2)\n(0.0, 0.0, 0.0, NaN)\n(3.0, -3.0, -0.0, -0.0)\n",
    );
    assert_eq!(t.real_plans, 3);
    let t = check(
        r#"my compose x y =
    my g r = (r+x)*0.25
    g(g(g y))
say: compose 8.0 4.0
say: compose 2.0 0.0"#,
        "2.6875\n0.65625\n",
    );
    assert_eq!((t.real_plans, t.nested_numeric), (2, 6));
    let t = check(
        r#"my apply x y = (x+y)-x
say: apply 9007199254740992.0 1.0
say: apply 9007199254740992 1"#,
        "0.0\n1\n",
    );
    assert_eq!(t.real_plans, 1);
    let large = format!(
        "my large x =\n{}    x\nsay: large 1.0",
        "    my x = x + 1.0\n".repeat(37)
    );
    let t = check(&large, "38.0\n");
    assert_eq!((t.real_plans, t.numeric_calls), (0, 1));
}

#[test]
fn numbered_branches_share_only_the_selected_results_and_calls() {
    let t = check(
        r#"my square x = x*x
my select x y =
    if x > y: square x
    else: if x == y: y else: y - x
my pair x y =
    my a = select x y
    if a > 1.0: (y, x, a)
    else: (x, a, x)
say: pair 3.0 1.0
say: pair 0.0 1.0
say: pair 1.0 1.0
say: pair 1.0 5.0"#,
        "(1.0, 3.0, 9.0)\n(0.0, 1.0, 0.0)\n(1.0, 1.0, 1.0)\n(5.0, 1.0, 4.0)\n",
    );
    assert_eq!((t.real_plans, t.nested_numeric), (4, 5));
    let t = check(
        r#"my z x = if x == 0.0: x else: 1.0/x
my route x = if x < 0.0: z (0.0 - x) else: z x
say: route (-0.0)
say: route (-4.0)
say: route (0.0 / 0.0)"#,
        "-0.0\n0.25\nNaN\n",
    );
    assert_eq!((t.real_plans, t.nested_numeric), (3, 3));
}

#[test]
fn control_imports_follow_references_and_keep_user_shadows() {
    let lib = Prelude::standard().unwrap();
    for (source, expected) in [
        (r#"say (once: each [1,2,3])"#, "just 1\n"),
        (
            r#"my pick () = each [2,3]
say (nondet::list: pick())
say (once: { my x = pick(); guard (x > 2); x })"#,
            "[2, 3]\njust 3\n",
        ),
        (
            r#"my choose xs = if any xs > 2: 1 else: 0
say (choose [1,2,3])"#,
            "1\n",
        ),
        (
            r#"my all x = x+1
say (all 4)"#,
            "5\n",
        ),
        (
            r#"say: catch nondet::branch():
    nondet::branch(), k -> k false"#,
            "false\n",
        ),
        (
            r#"my only xs = if all xs > 0: 3 else: 4
say (only [2,3])"#,
            "3\n",
        ),
    ] {
        diff(&lib, source, None, Some(expected));
    }
}

#[test]
fn a_numeric_join_changes_the_operation_but_keeps_the_payload() {
    check(
        r#"my w x y =
    my a = if x < y: x / y else: y
    (a, a + a, a * 2)
say: w 4 2
say: w 1 2
say: w 4.0 2.0
say: w 8 3"#,
        "(2, 4/1, 4/1)\n(1/2, 1/1, 1/1)\n(2.0, 4.0, 4.0)\n(3, 6/1, 6/1)\n",
    );
}

#[test]
fn a_float_join_selects_division_before_the_first_zero_divisor() {
    check(
        r#"my x = if 3 > 1: 1 else: 2.0
say x
say (x / 0)
say ((x + 9007199254740992) - 9007199254740992)"#,
        "1\ninf\n0.0\n",
    );
}

#[test]
fn a_dictionary_bound_does_not_widen_an_independent_integer_use() {
    check(
        r#"my w x y =
    my shift v = v + v * x
    my p = shift (y + x)
    my a = if p == x: p else: (x / y) * (p - y)
    (a, p, x - (p - p))
say: w 0.0 0.5
say: w (-1) 9"#,
        "(0.0, 0.5, 0.0)\n(1/1, 0, -1)\n",
    );
}

#[test]
fn a_numeric_floor_follows_the_call_through_two_wrappers() {
    check(
        r#"my f x =
    my a = if x > 2: 1 else: x
    (a, a.add(a), a + a * a)
my g n = f n
my h n = g n
say: h 4
say: h 4.0
say: h 7"#,
        "(1, 2, 2)\n(1, 2.0, 2.0)\n(1, 2, 2)\n",
    );
}

#[test]
fn each_resumption_keeps_the_numeric_floor_selected_by_its_caller() {
    let report = check(
        r#"act ask:
    our pick: () -> bool
my both (x: [ask] _) = catch x:
    ask::pick(), k -> k true + k false
my f x =
    my a = if x > 2: 1 else: x
    if ask::pick(): a + a else: a * a
say: both (f 4)
say: both (f 4.0)
say: both (f 7)"#,
        "3\n3.0\n3\n",
    );
    assert_eq!(report.resumes, 6);
}

#[test]
fn a_closed_function_alias_uses_the_dictionary_at_each_read() {
    check(
        r#"my f x =
    my a = if x > 2: 1 else: x
    (a, a + a, a + a * a)
my relay = f
my g = relay
my local g = g + 1
say: local 7
say: g 4
say: g 4.0
say: g 7"#,
        "8\n(1, 2, 2)\n(1, 2.0, 2.0)\n(1, 2, 2)\n",
    );
}

#[test]
fn applying_a_labeled_receiver_leaves_later_stages_latent() {
    check(
        include_str!("../fixtures/curried-sub-receiver.yu"),
        "10\n20\n30\n19\n7\n19\n8\n",
    );
    check(r"say: sub(\'done x -> x)(42)", "42\n");
    check(
        r"my f = sub \'d x x -> x
say: f 1 42",
        "42\n",
    );
}

#[cfg(not(target_family = "wasm"))]
#[test]
fn junction_search_inherits_candidates_in_an_external_inline_module() {
    use yu_core::effect::nominal::syntax::script::{RunInput, RunTarget};
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("entry.yu");
    let src = "use mod selection::*\nsay: take [1,3]\nsay: take [1,2]";
    fs::write(&path, src).unwrap();
    fs::write(
        dir.path().join("selection.yu"),
        "mod quant:\n    our choose xs = if any xs > 2: 1 else: 0\nour take xs = quant::choose xs",
    )
    .unwrap();
    RunInput::standard(&src.into(), Some(&path), true, true)
        .unwrap()
        .execute(|target| {
            let RunTarget::Registers(program) = target else {
                panic!("expected register execution");
            };
            assert_eq!(program.run(65536).unwrap(), b"1\n0\n");
            Ok(Vec::new())
        })
        .unwrap();
}

#[test]
fn a_cooperative_queue_runs_to_the_end_after_one_task_finishes() {
    let src = include_str!("../../../../examples/23_cooperative.yu");
    let t = check(src, "A1\nB1\nA2\nB2\nA3\n");
    // The initial split and three pauses each resume in both directions.
    assert_eq!((t.captures, t.resumes, t.forked), (4, 8, 4));
    let three = src.replace(
        "if task::split (): first ()",
        r#"if task::split ():
        if task::split (): first ()
        else:
            say "C1"
            pause ()
            say "C2""#,
    );
    check(&three, "A1\nB1\nC1\nA2\nB2\nC2\nA3\n");
}

#[test]
fn a_spread_retains_every_piece_and_an_aliased_seed() {
    check(
        r#"my step(a:list float, i:int):list float =
    if i>0: [0.5,..a,i+0.5,i+1.5] else: a
my initial = [6.5,7.5]
my xs = (0..<4).fold initial step
say initial
say xs
my twice a = [..a,13,..a,17]
say: twice [1,2,3]
say: twice []
say: [..(5..<8),10,11,12]"#,
        concat!(
            "[6.5, 7.5]\n",
            "[0.5, 0.5, 0.5, 6.5, 7.5, 1.5, 2.5, 2.5, 3.5, 3.5, 4.5]\n",
            "[1, 2, 3, 13, 1, 2, 3, 17]\n[13, 17]\n[5, 6, 7, 10, 11, 12]\n"
        ),
    );
}

#[test]
fn a_spread_can_follow_a_pattern_and_precede_an_effect() {
    check(
        r#"my more xs = case xs: [_,..rest] -> [..rest,8,9,10], [] -> [11]
my first = [4,5,6]
say: more first
say first
say: more []
my add a i =
    say i
    [..a, i]
say: (1..<5).fold [0] add"#,
        "[5, 6, 8, 9, 10]\n[4, 5, 6]\n[11]\n1\n2\n3\n4\n[0, 1, 2, 3, 4]\n",
    );
}

#[test]
fn appending_a_single_element_preserves_views_and_pending_resumptions() {
    check(
        r#"my walk xs n = case xs:
    [] -> [n]
    [_, ..tail] -> tail + [n]
my xs = [1,2,3,4]
say: (walk xs 7, xs, walk [5] 6)
say: walk [3,4,5] 8
my pair xs = (xs+[8], xs+[9])
say: pair [3,4]"#,
        "([2, 3, 4, 7], [1, 2, 3, 4], [6])\n[4, 5, 8]\n([3, 4, 8], [3, 4, 9])\n",
    );
    let r = check(
        r#"act pick:
    our get: () -> int
my choices(x: [pick] _) = catch x:
    pick::get(), k -> k 7 + k 9
    v -> v
my add xs = xs + [pick::get()]
say: choices: add [1,2]"#,
        "[1, 2, 7, 1, 2, 9]\n",
    );
    assert_eq!(r.resumes, 2);
}

#[test]
fn free_recursive_edges_snapshot_permuted_and_shared_arguments() {
    let report = check(
        r#"my loop4 n a b c =
    if n == 0: (a,b,c)
    else if n == 1: loop4 0 c a a
    else: loop4 (n-1) b c a
my original = [5,7]
say: loop4 5 original [1] [2,3]
say original"#,
        "([5, 7], [1], [1])\n[5, 7]\n",
    );
    assert!(report.strict_calls >= 5);
    assert!(report.tails >= 5);
}

#[test]
fn recursive_arguments_keep_pending_resumptions_and_captured_values() {
    let report = check(
        r#"act pick:
    our get: () -> int
my choose(x: [pick] _) = catch x:
    pick::get(), k -> k 3 + k 8
    v -> v
my add n xs f =
    if n == 0: xs
    else: add (n-1) (xs + [f n]) f
my run x = add 3 [x]: \i -> x+i
say: choose: run: pick::get()"#,
        "[3, 6, 5, 4, 8, 11, 10, 9]\n",
    );
    assert_eq!(report.resumes, 2);
}

#[test]
fn inequality_negates_resolved_equality_once_in_operand_order() {
    check(
        r#"my tick x = {say x; x}
say: (tick 1) != (tick 2)
say: (1!=1, 1 + 1 != 2, "a" != "b", [1, 2] != [1, 2])
my nan = 0.0/0.0
say: (nan != nan, -0.0 != 0.0)
struct P {x:int} with:
    pub p.eq q = p.x == q.x
my a = P {x:4}
my b = P {x:5}
say: (a != b, a != a)"#,
        "1\n2\ntrue\n(false, false, true, false)\n(true, false)\n(true, false)\n",
    );
}

#[test]
fn inclusive_comparisons_bind_each_operand_once_in_source_order() {
    check(
        "my tick x = {say x; x}
say: (tick 2) >= (tick 1)
say: (tick 3) <= (tick 3)
say: (tick 5) <= (tick 4)",
        "2\n1\ntrue\n3\n3\ntrue\n5\n4\nfalse\n",
    );
}

#[test]
fn inclusive_comparisons_preserve_unordered_values_and_both_zeros() {
    check(
        r#"my n = 0.0/0.0
say: (n >= n, n >= 1.0, 1.0 >= n, n <= n, n <= 1.0, 1.0 <= n)
say: (-0.0 >= 0.0, 0.0 <= -0.0, 1/2 <= 0.5, "abc" >= "ab")"#,
        "(false, false, false, false, false, false)\n(true, true, true, true)\n",
    );
}

#[test]
fn inclusive_comparisons_in_loop_and_case_guards() {
    check(
        "my f n =
    my $out: list int = []
    for i in 0..<n:
        if i >= 0: &out = $out + [i]
    builtin::length $out
say: f 4
say: case 1: x if x <= 1 -> 42, _ -> 0",
        "4\n42\n",
    );
}

#[test]
fn inclusive_comparisons_select_methods_separately_at_each_use() {
    check(
        "struct P {x:int} with:
    pub p.lt q = p.x > q.x
    pub p.gt q = p.x < q.x
    pub p.eq q = false
my a = P {x:4}
my b = P {x:5}
say: (4 >= 4, a >= b, a >= a, 4 <= 5, a <= b, b <= a)",
        "(true, true, false, true, false, true)\n",
    );
}

#[test]
fn mutual_returns_keep_product_fields_across_saved_activations() {
    check(
        "my p i = q i\nmy q i = if i == 0: (0,1) else: p (i-1)\nsay: p 3",
        "(0, 1)\n",
    );
    check(
        r#"struct r {a:int, b:int}
my p i = q i
my q i = if i == 0: r {a:0,b:1} else: p (i-1)
say: (p 3).b"#,
        "1\n",
    );
    check(
        r#"my p i = q i
my q i = if i == 0: (1,2) else:
    my t=p (i-1)
    (t.0+1,t.1+1)
say: p 256"#,
        "(257, 258)\n",
    );
    check(
        r#"my p i f = q i f
my q i f = if i == 0: f 5 else: p (i-1) f
my read n = p n (\i -> {say i; (i,i+1)})
say: read 3"#,
        "5\n(5, 6)\n",
    );
}

#[test]
fn numeric_conversion_before_a_whole_cell_store_keeps_the_unique_prefix() {
    for add in ["[i]", "[i*1.0]"] {
        let report = check(
            &format!(
                r#"my build n =
    my $xs: list float = []
    for i in 0..<n:
        &xs = $xs + {add}
    (builtin::length $xs, $xs[0], $xs[n-1])
say: build 512"#
            ),
            "(512, 0.0, 511.0)\n",
        );
        assert_eq!(report.copied_items, 0);
        assert_eq!(report.reused_lists, 511);
    }
}

#[test]
fn converted_appends_respect_saved_values_rhs_effects_and_reference_arguments() {
    check(
        r#"my extend &a n =
    for i in 0..<n:
        &a = $a + [i]
my $xs: list float = [2.5]
extend &xs 3
my old = $xs
&xs = $xs + {&xs = [9.0]; [4]}
say: (old,$xs)
&xs = $xs + $xs
say: $xs
my $large: list float = []
for i in 0..<3:
    &large = $large + [9007199254740992+i]
say: $large"#,
        "([2.5, 0.0, 1.0, 2.0], [2.5, 0.0, 1.0, 2.0, 4.0])\n\
         [2.5, 0.0, 1.0, 2.0, 4.0, 2.5, 0.0, 1.0, 2.0, 4.0]\n\
         [9007199254740992.0, 9007199254740992.0, 9007199254740994.0]\n",
    );
}

#[test]
fn destructured_fold_arguments_release_their_list_buffers() {
    let report = check(
        r#"my step (out, sum) i = (out+[1.0*i],sum+i)
my (a,n) = (0..<1024).fold ([],0) step
say: (builtin::length a,a[0],a[1023],n)"#,
        "(1024, 0.0, 1023.0, 523776)\n",
    );
    assert_eq!(report.copied_items, 0);
    assert_eq!(report.reused_lists, 1023);
    let report = check(
        r#"my step (out, total, prev) i =
    my value = (total-prev)*0.5+i
    if i < 4: (out,total+value,value)
    else: (out+[value],total+value,value)
my (xs,_,_) = (0..<512).fold ([],0.0,0.0) step
say: (builtin::length xs, xs[0],xs[1])"#,
        "(508, 5.5, 8.25)\n",
    );
    assert_eq!(report.copied_items, 0);
    assert_eq!(report.reused_lists, 507);
}

#[test]
fn destructuring_preserves_a_prior_list_or_an_outer_tuple_alias() {
    check(
        r#"my step (out, kept) i =
    my next = out+[i]
    if i == 4: (next,out)
    else: (next,kept)
my (a,b) = (0..<8).fold ([],[]) step
say: (a,b)"#,
        "([0, 1, 2, 3, 4, 5, 6, 7], [0, 1, 2, 3])\n",
    );
    check(
        r#"my step (out,base) i = (out+[i],base)
my src=[1,2,3]
my seed=(src,src)
my final = (4..8).fold seed step
say: final
say: seed
say: src"#,
        "([1, 2, 3, 4, 5, 6, 7, 8], [1, 2, 3])\n([1, 2, 3], [1, 2, 3])\n[1, 2, 3]\n",
    );
    check(
        r#"my step ((out, n) as pair) i = (pair, out+[i], n+i)
say: step ([1,2], 4) 9"#,
        "(([1, 2], 4), [1, 2, 9], 13)\n",
    );
}

#[test]
fn partial_application_and_conditional_growth_keep_old_fields() {
    check(
        r#"my step (out, n) i = (out+[i], n+i)
my push = step ([4,5],9)
say: push 1
say: push 3"#,
        "([4, 5, 1], 10)\n([4, 5, 3], 12)\n",
    );
    check(
        r#"my split (left,right) i =
    if std::int::mod i 2 == 0: (left+[i],right)
    else: (left,right+[i])
my seed = ([],[])
say: (0..<10).fold seed split
say: seed"#,
        "([0, 2, 4, 6, 8], [1, 3, 5, 7, 9])\n([], [])\n",
    );
}

#[test]
fn joined_strings_keep_saved_prefixes_and_evaluate_the_rhs_before_replacing() {
    check(
        r##"my extend &a n =
    for i in 0..<n:
        &a = $a+i.show+";"
my $s = "p"
extend &s 3
my old = $s
&s = $s + {&s = "discard"; "x"} + "!"
say: old
say: $s
&s = $s + $s
say: $s
my $t = "other"
&t = $s + "#" + $s
say: $t
say: $s
my f a = (a+"y",a+"z",a)
say: f old
say: (0..<4).fold "" \s i -> s+i.show+".""##,
        "p0;1;2;\np0;1;2;x!\np0;1;2;x!p0;1;2;x!\np0;1;2;x!p0;1;2;x!#p0;1;2;x!p0;1;2;x!\np0;1;2;x!p0;1;2;x!\n(p0;1;2;y, p0;1;2;z, p0;1;2;)\n0.1.2.3.\n",
    );
}

#[test]
fn joined_strings_keep_prior_boundaries_and_immutable_snapshots() {
    check(
        r#"my $s = ("a".repeat 32) + "e"
say: std::text::str::index_range_raw $s 32 33
say: std::text::str::index_range_raw $s 32 33
&s = $s + "́\r"
&s = $s + "\n" + "犬"
say: std::text::str::index_range_raw $s 32 33
say: std::text::str::index_range_raw $s 32 33
say: ($s).lines.index 1
say: ($s).lines.index 1
&s = $s + "猫"
say: ($s).lines.index 1
say: ($s).len
say: $s == (("a".repeat 32)+"é\r\n犬猫")"#,
        "e\ne\né\né\n犬\n犬\n犬猫\n36\ntrue\n",
    );
}

#[test]
fn joined_strings_are_independent_after_resuming_twice() {
    let report = check(
        r#"act pick:
    our get: () -> str
my choices(x: [pick] _) = catch x:
    pick::get(), k -> k "L" + k "R"
    v -> v
my choose s =
    my $acc = s
    &acc = $acc+"*"
    &acc = $acc+pick::get()+"!"
    $acc
say: choices: choose "p""#,
        "p*L!p*R!\n",
    );
    assert_eq!(report.resumes, 2);
}
