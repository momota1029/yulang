//! Exercise both entries of the same register program past the native
//! threshold. The small companion cases also run the original VM.
use super::*;

fn run(src: &str, expected: &str, committed: usize, stopped: usize) -> Report {
    with_native(src, expected, committed, stopped, committed)
}

fn with_native(
    src: &str,
    expected: &str,
    committed: usize,
    stopped: usize,
    compiled: usize,
) -> Report {
    let p = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    let (out, stats) = p.observe(65536).unwrap();
    assert_eq!(out, expected.as_bytes(), "{src}");
    assert_eq!(p.run(65536).unwrap(), out, "{src}");
    assert_eq!(
        (stats.local_steps, stats.local_stops),
        (committed, stopped),
        "{src}"
    );
    let native = cfg!(all(feature = "jit", target_pointer_width = "64"));
    assert_eq!(stats.local_native_steps, if native { compiled } else { 0 });
    stats
}

#[test]
fn signed_branches_keep_the_call_count_and_old_values() {
    let src = r#"my $a = 10
my $b = 15
my $sum = 0
for i in -20000..20000:
    my prev = $a
    &a = $b
    &b = prev
    if builtin::int_mod i 3 == 0:
        &sum = $sum + builtin::int_div i (-7)
    else:
        &sum = $sum + $a
say: ($sum,$a,$b)"#;
    let mut sum = 0;
    let (mut x, mut y) = (10, 15);
    for i in -20000..=20000 {
        (x, y) = (y, x);
        sum += if i % 3 == 0 { i / -7 } else { x };
    }
    let report = run(src, &format!("({sum}, {x}, {y})\n"), 40001, 0);
    assert_eq!(report.primitives, 40001 + 13333);
}

#[test]
fn native_guards_leave_the_uncommitted_item_for_arbitrary_precision_arithmetic() {
    let src = r#"my $n = 9223372036854742807
my $calls = 0
for i in 0..<33003:
    &calls = $calls + 1
    &n = $n + 1
say: ($calls, $n)"#;
    run(src, "(33003, 9223372036854775810)\n", 33000, 1);
    for (op, answer) in [("div", "9223372036854775808"), ("mod", "0")] {
        let src = format!(
            r#"my $n = -9223372036854775808
my $v = 0
for i in 0..33000:
    &v = builtin::int_{op} $n (i - 33001)
say $v"#
        );
        run(&src, &format!("{answer}\n"), 33000, 1);
    }
}

#[test]
fn reads_and_delayed_stores_keep_the_snapshot_across_last() {
    let src = r#"my $a = (0..35000).map: \i -> i*i
my old = $a
for i in 0..35000:
    &a[i] = $a[i] + 1
    if i == 33000: last
my $count = 0
for i in 0..35000:
    if $a[i] > i*i: &count = $count + 1
say: ($count, old[33000], $a[33000], $a[33001])"#;
    let stats = run(
        src,
        "(33001, 1089000000, 1089000001, 1089066001)\n",
        33000 + 35001,
        1,
    );
    assert_eq!(stats.requests, 1);
}

#[test]
fn invalid_addresses_and_zero_divisors_leave_the_original_failure() {
    for (op, message) in [
        (
            "&a[i+1000] = i",
            "index 35000 out of bounds for length 35000",
        ),
        (
            "&a[i] = $a[32999-i]",
            "index -1 out of bounds for length 35000",
        ),
        (
            "&a[i] = $b[i]",
            "index 33007 out of bounds for length 33007",
        ),
        (
            "&b[i] = $a[i]",
            "index 33007 out of bounds for length 33007",
        ),
        (
            "&a[i] = $b[33006-i]",
            "index -1 out of bounds for length 33007",
        ),
        (
            "&a[i] = $r[i]",
            "index 33007 out of bounds for length 33007",
        ),
        (
            "&a[i] = $r[33006-i]",
            "index -1 out of bounds for length 33007",
        ),
        ("&a[i] = builtin::int_div 40 (33000-i)", "division by zero"),
        ("&a[i] = builtin::int_mod 40 (33000-i)", "division by zero"),
    ] {
        let src = format!(
            r#"my $a = (0..<35000).map: \i -> i*i
my $b = (0..<33007).map: \i -> 2*i
my $r:array int = [..(17..<33024)]
say "before"
for i in 0..<35000:
    {op}
say "after""#
        );
        assert_abort(&src, message);
    }
}

#[test]
fn common_store_stops_before_the_first_invalid_item() {
    for (first, message) in [
        ("(-1)", "index -1 out of bounds for length 33000"),
        ("0", "division by zero"),
    ] {
        // At 33000 the right hand side fails before the assignment.
        let src = format!(
            r#"my $out = (0..<33000).map: \i -> i+i
say "before"
for i in {first}..<33002:
    if i < 1: &out[i] = i
    else: &out[i] = builtin::int_div 40 (33000-i)
say "after""#
        );
        assert_abort(&src, message);
    }
}

fn assert_abort(src: &str, message: &str) {
    use yu_core::effect::nominal::syntax::script::RunError;
    let p = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    let mut out = Vec::new();
    let result = p.run_to(&mut out, 65536);
    assert!(
        matches!(result,Err(RunError::Abort(ref m)) if m.as_ref()==message),
        "{src} {result:?}"
    );
    assert_eq!(out, b"before\n");
}

#[test]
fn repeated_open_ranges_charge_only_the_completed_work() {
    let src = r#"my count n =
    my $s = 0
    for i in 0..:
        if i == n: last
        &s = $s + 1
    $s
my $sum = 0
for i in 1..111:
    &sum = $sum + count 500
say $sum"#;
    let p = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    let (out, stats) = p.observe(65536).unwrap();
    assert_eq!(out, b"55500\n");
    assert_eq!(p.run(65536).unwrap(), out);
    assert_eq!((stats.local_steps, stats.local_stops), (55500, 111));
    if cfg!(all(feature = "jit", target_pointer_width = "64")) {
        assert!(stats.local_native_steps > 0 && stats.local_native_steps < stats.local_steps);
    } else {
        assert_eq!(stats.local_native_steps, 0);
    }
}

#[test]
fn the_first_item_past_the_batch_limit_is_still_live() {
    run(
        r#"my $s = 0
for i in 0..4194306:
    if i > 0: &s = $s + 1
say $s"#,
        "4194306\n",
        4194304,
        1,
    );
}

#[test]
fn indexed_columns_rebind_lengths_and_borrow_distinct_readers() {
    let src = r#"my choose(keys:list float, ids:list int, n:int) =
    my $out = (0..<n).map: \i -> i*i+3
    my snapshot = $out
    for i in 0..<n:
        my j = ids[i]
        if keys[j] < keys[i]: &out[i] = j
        else: &out[i] = i
    say: ($out[0], $out[1], $out[n-1], snapshot[0], snapshot[n-1])
my go n =
    my keys = (0..n).map: \i -> 1.0*std::int::mod(i,2)
    my ids = (0..<(n+5)).map: \i -> n-1-i
    choose(keys, ids, n)
go 32768
go 40000"#;
    run(
        src,
        "(0, 32766, 0, 3, 1073676292)\n(0, 39998, 0, 3, 1599920004)\n",
        32768 + 40000,
        0,
    );
}

#[test]
fn first_range_store_keeps_the_snapshot_and_the_prefix_counters() {
    let src = r#"my $out:array int = [..(3..<35003)]
my saved = $out
my $n = 0
for i in 7..<35007:
    &out[i-7] = builtin::int_mod i 4
    &n = $n + 1
say: ($n, $out[0], $out[34999], saved[0], saved[34999])"#;
    let stats = with_native(src, "(35000, 3, 2, 3, 35002)\n", 35000, 0, 34999);
    assert_eq!(stats.primitives, 35000);
}

#[test]
fn a_seeded_range_enters_the_numeric_loop_on_its_first_item() {
    let src = r#"my $out:array int = [..(3..35003)]
my saved = $out
&out[0] = 42
my seed = $out
for i in 1..35000:
    &out[i] = $out[i-1] + 1
say: (saved[0], seed[0], seed[35000], $out[35000])"#;
    run(src, "(3, 42, 35003, 35042)\n", 35000, 0);
}

#[test]
fn first_iteration_can_skip_a_range_store_or_stop_before_it() {
    for (cut, committed, native) in [(0, 0, 0), (1, 1, 0), (33001, 33001, 0)] {
        let src = format!(
            r#"my $out:array int = [..(3..<35003)]
my $n = 0
for i in 0..<35000:
    if i == {cut}: last
    &n = $n + 1
    if i > 0: &out[i] = i-2
say: ($n, $out[0], $out[33000], $out[33001])"#
        );
        let v = if cut > 33000 { 32998 } else { 33003 };
        with_native(
            &src,
            &format!("({cut}, 3, {v}, 33004)\n"),
            committed,
            1,
            native,
        );
    }
}

#[test]
fn both_comparison_orders_keep_signed_zero_and_unordered_keys() {
    // Each group of 20 has eight positive, eight negative, three
    // signed zero and one unordered quotient (0/0). Compare against
    // the zero in row two so both operands are packed column reads.
    let src = r#"my test(xs:list float) =
    my $score = 0
    for i in 0..<32780:
        my x = xs[i]
        my y = xs[2]
        my value =
            if x > y: 1
            else if x == y: 2
            else if x < y: 4
            else: 8
        &score = $score+value
    say $score
my xs = (0..<32780).map: \i -> (1.0*(builtin::int_mod i 5)-2.0)/(1.0*(builtin::int_mod i 4)-1.0)
test xs"#;
    check(&src.replace("32780", "20"), "54\n");
    run(src, "88506\n", 32780, 0);
}

#[test]
fn adjacent_branches_keep_the_comparison_and_its_negation_on_both_arms() {
    let src = r#"my $a = false
my $b = true
my $count = 0
for i in -17000..<18000:
    my neg = i < 0
    my nonneg = not neg
    if nonneg:
        &a = neg
        &b = nonneg
        &count = $count + 1
    else:
        &a = nonneg
        &b = neg
    if $a == $b: &count = $count - 3
say: ($a, $b, $count)"#;
    run(src, "(false, true, 18000)\n", 35000, 0);
}

#[test]
fn discarded_conditional_result_preserves_the_store_on_every_match() {
    let src = r#"my $out:array int = [..(0..<32768)]
my $start = 0
for i in 0..<32768:
    if builtin::int_mod i 7 == 3: &start = i
    &out[i] = $start
say: ($out[2], $out[3], $out[9], $out[10], $out[32767], $start)"#;
    with_native(src, "(0, 3, 3, 10, 32763, 32763)\n", 32768, 0, 32767);
}

#[test]
fn range_and_packed_readers_share_the_same_site_without_stale_origins() {
    let src = r#"my reverse(xs:list int, n:int) =
    my $out:array int = [..(0..<n)]
    my saved = $out
    for i in 0..<n:
        &out[i] = xs[n-1-i]
    say: ($out[0], $out[n-1], saved[n-1])
my squares = (0..<32769).map: \i -> i*i
reverse([..(-7..<32761)],32768)
reverse(squares,32769)
reverse([..(9223372036854743040..9223372036854775807)],32768)
reverse([..((-9223372036854775808)..<(-9223372036854743040))],32768)"#;
    with_native(
        src,
        "(32760, -7, 32767)\n\
         (1073741824, 0, 32768)\n\
         (9223372036854775807, 9223372036854743040, 32767)\n\
         (-9223372036854743041, -9223372036854775808, 32767)\n",
        131073,
        0,
        131069,
    );
}

#[test]
fn both_arms_write_at_the_current_index_after_a_nonzero_start() {
    let src = r#"my run n =
    my $out:array int = [..(0..<n)]
    my saved = $out
    my $count = 0
    for i in 7..<(n+1):
        if i == n: last
        if builtin::int_mod i 2 == 0: &out[i] = i+1
        else: &out[i] = 0-i
        &count += 1
    say: ($count, $out[6], $out[7], $out[n-1], saved[n-1])
run 33011
run 33018"#;
    let stats = with_native(
        src,
        "(33004, 6, -7, 33011, 33010)\n(33011, 6, -7, -33017, 33017)\n",
        66015,
        2,
        66013,
    );
    assert_eq!(stats.primitives, 66015);
}

#[test]
fn paths_without_a_store_can_pass_both_ends_of_the_column() {
    let src = r#"my $out = (0..<33000).map: \i -> 2*i
my $seen = 0
for i in (-5)..<33005:
    if not (i < 0) and i < 33000: &out[i] = i+1
    &seen += 1
say: ($seen, $out[0], $out[32999])"#;
    with_native(src, "(33010, 1, 33000)\n", 33010, 0, 33010);
}

#[test]
fn nested_stores_count_only_executed_items_and_reuse_the_outer_values() {
    run(
        r#"my $xs = (0..<520).map: \i -> i*i
my old = $xs
my $n = 0
for i in 1..40000:
    &n = $n + 1
    if i < 5:
        for j in i..4: &xs[i*j] = i
    else:
        for j in 4..<3: &xs[j*i] = i
say: ($n, old[12], $xs[4], $xs[12], $xs[16], $xs[20])"#,
        "(40000, 144, 2, 3, 4, 400)\n",
        40010,
        0,
    );
}

#[test]
fn both_signs_and_zero_are_valid_inner_strides() {
    run(
        r#"my $xs = (0..<520).map: \i -> i*i
for i in 1..40000:
    for j in -7..(-4): &xs[j*(-2)] = i
for i in 1..40000:
    for j in -3..3: &xs[0*j] = i
say: ($xs[0], $xs[8], $xs[13], $xs[14])"#,
        "(40000, 40000, 169, 40000)\n",
        40000 * (1 + 4 + 1 + 7),
        0,
    );
}

#[test]
fn float_cells_use_the_last_store_and_keep_separate_rounding_steps() {
    run(
        r#"my $x = 1.0
my $y = 0.0
my $z = 0.0
for i in 0..<32768:
    &y = $y - $x
    &x = $x + $y
    &z = $z + (1.0000000000000002*0.9999999999999999 - 1.0)
say: ($x,$y,$z)"#,
        "(-1.0, -1.0, 0.0)\n",
        32768,
        0,
    );
}

#[test]
fn partial_float_update_on_the_exit_turn_is_replayed_once() {
    run(
        r#"my $x = 0.5
for i in 0..<33100:
    &x = $x + 3.25
    if i == 31017: last
    &x = $x - 3.0
say: $x"#,
        "7758.0\n",
        31017,
        1,
    );
}

#[test]
fn an_unordered_float_store_does_not_turn_into_integer_equality() {
    run(
        r#"my $x = 0.0
my $count = 0
for i in 0..<32769:
    &x = $x / $x
    if $x == $x: &count = $count+1
say: ($count, $x)"#,
        "(0, NaN)\n",
        32769,
        0,
    );
}
