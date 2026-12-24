//! Compare the scalar interpreter, the register image and observation mode.
//! The small cases keep the normal VM exercised even after loop selection.
use super::*;

#[path = "local_loops/long.rs"]
mod long;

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
    // The outer loop still owns its nested handler. The marking loops
    // and the count should both complete in the word evaluator.
    let marks: usize = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]
        .iter()
        .map(|p| 1000 / p - p + 1)
        .sum();
    assert_eq!(stats.local_steps, marks + 999);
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
