//! Compare the scalar interpreter, the register image and observation mode.
//! The small cases keep the normal VM exercised even after loop selection.
use super::*;

#[path = "local_loops/entry.rs"]
mod entry;
#[path = "local_loops/forward.rs"]
mod forward;
#[path = "local_loops/long.rs"]
mod long;
#[path = "local_loops/ordered.rs"]
mod ordered;
#[path = "local_loops/resumed.rs"]
mod resumed;

#[test]
fn signed_division_preserves_truncation_and_widens_at_the_operation() {
    check(
        r#"my test x y =
    say: builtin::int_div x y
    say: builtin::int_mod x y
test (-17) 3
test 17 (-3)
test (-17) (-3)
test (-9223372036854775808) (-1)
test 922337203685477580812345 7"#,
        "-5\n-2\n-5\n2\n5\n-2\n9223372036854775808\n0\n131762457669353940116049\n2\n",
    );
}

#[test]
fn stores_respect_the_visible_origin_and_all_previous_owners() {
    check(
        r#"my $xs = [4,3,2,1]
my saved = $xs
for i in 0..3:
    &xs[i] = $xs[i] + 10
say saved
say $xs
my rest = case $xs:
    [_,..ys] -> ys
    [] -> []
my $pieces = rest
&pieces[0] = 0
say rest
say $pieces"#,
        "[4, 3, 2, 1]\n[14, 13, 12, 11]\n[13, 12, 11]\n[0, 12, 11]\n",
    );
}

#[test]
fn packed_cells_detach_from_snapshots_and_admit_wider_writes() {
    check(
        r#"my $flags = (0..<520).map: \_ -> true
my previous = $flags
&flags[0] = false
&flags[519] = false
say: (previous[0], previous[519], $flags[0], $flags[519])
my $xs = (0..<520).map: \i -> i * i
my shared = $xs
&xs[17] = 4
&xs[18] = 18446744073709551616
say: (shared[17], shared[18], $xs[17], $xs[18])"#,
        "(true, true, false, false)\n(289, 324, 4, 18446744073709551616)\n",
    );
}

#[test]
fn two_resumptions_each_keep_the_suspended_state() {
    check(
        r#"act ask:
    our get: () -> int
my choose (f:[ask] _) = catch f:
    ask::get (), k -> k 41 + k 80
    x -> x
my run () =
    my $a = [1,2,3]
    &a[1] = ask::get ()
    $a
say: choose: run ()"#,
        "[1, 41, 3, 1, 80, 3]\n",
    );
}

#[test]
fn two_integer_cells_follow_separate_branches_of_an_open_range() {
    let src = r#"my count (v:int) =
    my $x = v
    my $steps = 0
    for _ in 0..:
        if $x == 1: last
        &x = if builtin::int_mod $x 2 == 0: std::int::div $x 2 else: 3 * $x + 1
        &steps = $steps + 1
    $steps
my total n =
    my $sum = 0
    for i in 1..n:
        &sum = $sum + count i
    $sum
say: total 100"#;
    let stats = check(src, "3142\n");
    assert_eq!(stats.local_steps, 3142);
    assert_eq!(stats.local_stops, 100);
    assert_eq!(stats.primitives, 5279);
    assert_eq!(stats.requests, 100);
}

#[test]
fn packed_marks_accept_indexed_stores_and_conditional_counts() {
    let src = r#"my primes (n:int) =
    my $flags = (0..n).map: \_ -> true
    for i in 2..n:
        if i * i > n: last
        if $flags[i]:
            for j in i..(std::int::div n i):
                &flags[i * j] = false
    my $total = 0
    for k in 2..n:
        if $flags[k]: &total = $total + 1
    $total
say: primes 1000"#;
    let stats = check(src, "168\n");
    // Thirty outer iterations commit before the first local exit.
    // Include the nested stores and the separate counting pass.
    let marks: usize = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]
        .iter()
        .map(|p| 1000 / p - p + 1)
        .sum();
    assert_eq!(stats.local_steps, marks + 30 + 999);
}

#[test]
fn swaps_observe_the_old_registers_and_new_reads_see_each_store() {
    check(
        r#"my $a = 17
my $b = 26
my $total = 0
for i in 1..301:
    my old = $a
    &a = $b
    &b = old
    &total = $total + $a
say: ($a,$b,$total)"#,
        "(26, 17, 6476)\n",
    );
}

#[test]
fn overflow_reenters_at_the_item_before_any_of_its_writes() {
    let stats = check(
        r#"my $n = 9223372036854775805
my $calls = 0
for i in 0..<10:
    &calls = $calls + 1
    &n = $n + 1
say: ($calls,$n)"#,
        "(10, 9223372036854775815)\n",
    );
    assert_eq!((stats.local_steps, stats.local_stops), (2, 1));
}

#[test]
fn branch_effects_and_local_exits_see_each_update_exactly_once() {
    let stats = check(
        r#"my $s = 0
for i in 0..<10:
    &s = $s + 1
    if i == 5: say $s
    if i == 7: last
say $s"#,
        "6\n8\n",
    );
    assert_eq!((stats.local_steps, stats.local_stops), (5, 1));
}

#[test]
fn a_stop_after_an_index_update_does_not_replay_that_update() {
    let stats = check(
        r#"my $marks = (0..<550).map: \i -> i*i
my before = $marks
for i in 0..<500:
    &marks[i] = $marks[i] + 1
    if i == 303: say i
say: ($marks[0], $marks[303], $marks[499], before[303])"#,
        "303\n(1, 91810, 249002, 91809)\n",
    );
    assert_eq!((stats.local_steps, stats.local_stops), (303, 1));
}

#[test]
fn failed_index_and_divisor_keep_the_original_abort_and_prefix() {
    use yu_core::effect::nominal::syntax::script::RunError;
    for (op, message) in [
        ("&a[i+250] = i", "index 520 out of bounds for length 520"),
        ("&a[269-i] = i", "index -1 out of bounds for length 520"),
        ("&a[i] = builtin::int_div 40 (270-i)", "division by zero"),
        ("&a[i] = builtin::int_mod 40 (270-i)", "division by zero"),
    ] {
        let src = format!(
            r#"my $a = (0..<520).map: \i -> i*i
say "begin"
for i in 0..<500:
    {op}
say "end""#
        );
        let (script, p) = Prelude::standard()
            .unwrap()
            .compile_cps_at(src.into(), None)
            .unwrap();
        let (mut reference, mut actual) = (Vec::new(), Vec::new());
        for result in [
            script
                .run_with_host(&mut reference, 128, Host::Preview)
                .map(drop),
            p.run_to(&mut actual, 128),
        ] {
            assert!(
                matches!(result,Err(RunError::Abort(ref m)) if m.as_ref()==message),
                "{op} {result:?}"
            );
        }
        assert_eq!(reference, b"begin\n");
        assert_eq!(actual, reference);
    }
}

#[test]
fn later_aliases_select_the_actual_cell_for_each_read_and_write() {
    let stats = check(
        r#"my modify &left &right =
    for i in 0..<20:
        &left = $left + 2
        &right = $right + $left
my $a = 1
my $b = 10
modify &a &b
say: ($a,$b)
modify &a &a
say: ($a,$b)"#,
        "(41, 450)\n(47185916, 450)\n",
    );
    // A pair of distinct references can use two registers. When both
    // name the same cell, the second write must see the first one.
    assert_eq!(stats.local_steps, 20);
}

#[test]
fn two_resumptions_detach_the_array_and_run_the_next_loop_independently() {
    let stats = check(
        r#"act ask:
    our get: () -> int
my choose (f:[ask] _) = catch f:
    ask::get (), k -> choose (k 10) + choose (k 20)
    x -> x
say: choose:
    my $a = (0..519).map: \i -> i*i
    my $n = 0
    for i in 0..519:
        &a[i] = $a[i] + 1
        if i == 350: &n = ask::get ()
    for j in 0..519:
        &a[j] = $a[j] + $n
    [$a[0],$a[350],$a[519]]"#,
        "[11, 122511, 269372, 21, 122521, 269382]\n",
    );
    assert_eq!(stats.local_steps, 350 + 2 * 520);
    assert_eq!(stats.local_stops, 1);
}

#[test]
fn updating_a_column_forgets_facts_about_its_previous_elements() {
    check(
        r#"my $a = (0..<4096).map: \i -> i+0.0
say: $a.fold 0.0 (\s x -> s+x)
&a[17] = 123.0
say: $a.fold 0.0 (\s x -> s+x)"#,
        "8386560.0\n8386666.0\n",
    );
}

#[test]
fn redo_next_and_last_resume_at_the_original_handler() {
    let stats = check(
        r#"my $n = 0
for i in 0..<12:
    &n = $n + 1
    if $n == 5: redo
    if i == 6: next
    if i == 10: last
say $n"#,
        "12\n",
    );
    assert_eq!((stats.local_steps, stats.local_stops), (4, 1));
    assert_eq!(stats.requests, 3);
}

#[test]
fn an_open_range_keeps_growing_past_the_last_machine_word() {
    let stats = check(
        r#"my $n = 0
for i in 9223372036854775806..:
    &n = $n + 1
    if $n == 3:
        say i
        last
say $n"#,
        "9223372036854775808\n3\n",
    );
    assert_eq!((stats.local_steps, stats.local_stops), (2, 1));
}

#[test]
fn indexed_reads_follow_current_columns_and_preserve_snapshots() {
    let stats = check(
        r#"my select(keys:list float) =
    my $ids:array int = [..(0..<320)]
    my $out:array int = [..(10..<330)]
    my old = $out
    for i in 0..<320:
        my a = $ids[i]
        my b = $ids[319-i]
        if keys[b] < keys[a]: &out[i] = b
        else: &out[i] = a
    say: ($out[0], $out[159], $out[160], $out[319], old[0], old[319])
select: (0..<320).map: \i -> 1.0*i"#,
        "(0, 159, 159, 0, 10, 329)\n",
    );
    assert_eq!((stats.local_steps, stats.local_stops), (320, 0));
}

#[test]
fn a_failed_iteration_resumes_with_its_indexed_target_unwritten() {
    let stats = check(
        r#"my $a:array int = [..(4..<524)]
my $b:array int = [..(1..<521)]
my original = $b
for i in 0..<520:
    &b[i] = $a[i] + $b[i]
    if i == 315: say i
say: ($b[0], $b[315], $b[519], original[315])"#,
        "315\n(5, 635, 1043, 316)\n",
    );
    assert_eq!((stats.local_steps, stats.local_stops), (315, 1));
}

#[test]
fn cached_indexed_operands_recheck_cell_aliases_on_every_call() {
    let stats = check(
        r#"my update &src &dst =
    for i in 1..<12:
        &dst[i] = $src[i-1] + 2
my $x:array int = [..(0..<12)]
my $y:array int = [..(10..<22)]
update &x &y
say: ($x[11], $y[11])
update &x &x
say: ($x[2], $x[11])"#,
        "(11, 12)\n(4, 22)\n",
    );
    assert_eq!((stats.local_steps, stats.local_stops), (11, 0));
}

#[test]
fn range_suffix_keeps_its_origin_on_the_first_store() {
    let stats = check(
        r#"my xs:list int = [..(-2..<14)]
my $a = case xs:
    [_,..ys] -> ys
    [] -> []
my $b:array int = [..(2..<17)]
my kept = $a
for i in 0..<15:
    &a[i] = $b[i] - $a[i]
say: (xs[1], kept[14], $a[0], $a[14])"#,
        "(-1, 13, 3, 3)\n",
    );
    assert_eq!((stats.local_steps, stats.local_stops), (15, 0));
}

#[test]
fn conditional_statement_keeps_the_returned_tag_when_observed() {
    check(
        r#"my $n = 0
for i in 0..<4:
    my result = if i == 2: &n = $n+1
    say result
say $n"#,
        "nil\nnil\njust ()\nnil\n1\n",
    );
}

#[test]
fn repeated_reads_need_one_slot_while_the_index_and_column_are_unchanged() {
    // Separate slots for every load and sum would exceed the word bank.
    let terms = ["xs[i]"; 36].join(" + ");
    let src = format!(
        r#"my repeat(xs:list int) =
    my $out:array int = [..(0..<5)]
    for i in 0..<5:
        &out[i] = {terms}
    $out
say: repeat [..(1..<6)]"#
    );
    let report = check(&src, "[36, 72, 108, 144, 180]\n");
    assert_eq!((report.local_steps, report.local_stops), (5, 0));
}

#[test]
fn reads_follow_reassigned_indices_and_stay_on_the_selected_branch() {
    let report = check(
        r#"my choose(xs:list int, ys:list int) =
    my $k = 0
    my $out:array int = [..(0..<8)]
    for i in 0..<8:
        my v = xs[$k]
        &k = i+1
        if builtin::int_mod i 2 == 0:
            &out[i] = v+xs[$k]+ys[i]
        else:
            &out[i] = xs[i]-ys[i]+v
    $out
say: choose [..(10..<19)] [..(90..<98)]"#,
        "[111, -69, 117, -67, 123, -65, 129, -63]\n",
    );
    assert_eq!((report.local_steps, report.local_stops), (8, 0));
}

#[test]
fn strided_last_statement_preserves_snapshots_and_counts_empty_ranges() {
    let stats = check(
        r#"my $xs = (0..<520).map: \i -> i*i
my old = $xs
my $count = 0
for i in 0..4:
    &count = $count + i
    for j in i..<3: &xs[j*4] = i
for i in 1..2:
    for j in -5..(-3): &xs[(-2)*j] = i
say: (old[8], $xs[0], $xs[4], $xs[6], $xs[8], $xs[10], $count)"#,
        "(64, 0, 1, 2, 2, 2, 10)\n",
    );
    assert_eq!(stats.local_steps, 5 + 6 + 2 + 6);
}

#[test]
fn an_inner_failure_aborts_at_the_original_index() {
    use yu_core::effect::nominal::syntax::script::RunError;
    let src = r#"my $a = (0..<520).map: \_ -> true
say "start"
for i in 1..40000:
    for j in 1..3: &a[i*j] = false
say "end""#;
    let p = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    let mut out = Vec::new();
    let err = p.run_to(&mut out, 65536).unwrap_err();
    assert!(
        matches!(err,RunError::Abort(ref m) if m.as_ref()=="index 522 out of bounds for length 520"),
        "{err:?}"
    );
    assert_eq!(out, b"start\n");
    assert!(p.observe(65536).is_err());
}

#[test]
fn global_inputs_and_a_written_alias_bind_in_instruction_order() {
    let t = check(
        r#"my left = (0..<601).map: \i -> i+2
my right = (0..<601).map: \i -> i+3
my $work = left
my $sum = 0
for i in 1..600:
    my old = $work[i]
    &work[i] = left[i-1]+right[i]
    &sum = $sum+old
say: (left[0],left[600],$work[0],$work[600],$sum)"#,
        "(2, 602, 2, 1204, 181500)\n",
    );
    assert!(t.local_steps >= 600, "{t:?}");
}

#[test]
fn read_only_columns_are_rebound_for_each_closure() {
    let t = check(
        r#"my build (ys:list int) =
    my scan n =
        my $s = 0
        my $last = 0
        for i in 0..<n:
            &s = $s+ys[i]
            &last = ys[i]
        ($s,$last)
    scan
my a = build ((0..<512).map: \i -> i+1)
my b = build ((0..<711).map: \i -> i+7)
say: (a 512, b 711, a 500)"#,
        "((131328, 512), (257382, 717), (125250, 500))\n",
    );
    assert!(t.local_steps >= 1723, "{t:?}");
}
