//! An indexed store is visible to later loads of the same cell, but
//! the next iteration may start only after the entire item commits.
use super::*;

#[test]
fn copies_keep_the_version_visible_at_their_load() {
    // Even the first lookup of the old version follows the store.
    let stats = check(
        r#"my $xs = (0..<520).map: \i -> i*i
my $s = 0
for i in 0..<4:
    my before = $xs
    my old = before
    &xs[i] = i+10
    my after = $xs
    my current = after
    &s = $s + 100*old[i] + current[i] + $xs[i]
say: ($s, $xs[3])"#,
        "(1492, 13)\n",
    );
    assert_eq!((stats.local_steps, stats.local_stops), (4, 0));
}

#[test]
fn a_dominating_read_is_reusable_only_when_the_indices_differ() {
    let src = r#"my $xs = (0..<520).map: \i -> i*i
my $s = 0
for i in 0..<32772:
    my j = builtin::int_mod i 2
    my k = builtin::int_mod i 3
    my old = $xs[k]
    &xs[j] = $xs[j]+10
    &s = $s + $xs[k] - old
say: ($s, $xs[0], $xs[1], $xs[2])"#;
    // The indices coincide twice every six iterations.
    let stats = check(&src.replace("32772", "6"), "(20, 30, 31, 4)\n");
    assert_eq!((stats.local_steps, stats.local_stops), (6, 0));

    let p = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    let (out, stats) = p.observe(65536).unwrap();
    assert_eq!(out, b"(109240, 163860, 163861, 4)\n");
    assert_eq!(p.run(65536).unwrap(), out);
    assert_eq!((stats.local_steps, stats.local_stops), (32772, 0));
    let native = cfg!(all(feature = "jit", target_pointer_width = "64"));
    assert_eq!(stats.local_native_steps, if native { 32772 } else { 0 });
}

#[test]
fn distinct_cells_sharing_a_column_and_two_references_to_one_cell() {
    let stats = check(
        r#"my update &src &dst =
    my $s = 0
    for i in 0..<4:
        &dst[i] = $dst[i]+10
        &s = $s + $dst[i] - $src[i]
    $s
my $a = (0..<520).map: \i -> i*i
my $b = $a
say: update &a &b
say: ($a[3], $b[3])
say: update &a &a
say: ($a[3], $b[3])"#,
        "40\n(9, 19)\n0\n(19, 19)\n",
    );
    // The second call must decline the cached disjoint-column plan.
    assert_eq!((stats.local_steps, stats.local_stops), (4, 0));
}

#[test]
fn a_conditional_float_store_is_visible_only_on_its_own_path() {
    let stats = check(
        r#"my $xs = (0..<520).map: \i -> i+0.0
my $s = 0.0
for i in 0..<4:
    if i < 2: &xs[i] = $xs[i]+0.5
    &s = $s + $xs[i]
say: ($s, $xs[1], $xs[2])"#,
        "(7.0, 1.5, 2.0)\n",
    );
    assert_eq!((stats.local_steps, stats.local_stops), (4, 0));
}

#[test]
fn overflow_after_a_forwarded_read_replays_the_entire_item_once() {
    let stats = check(
        r#"my $xs = (0..<520).map: \i -> i*i
my $s = 9223372036854775804
for i in 0..<4:
    &xs[0] = $xs[0]+1
    &s = $s + $xs[0]
say: ($s, $xs[0])"#,
        "(9223372036854775814, 4)\n",
    );
    assert_eq!((stats.local_steps, stats.local_stops), (2, 1));
}

#[test]
fn both_resumptions_see_the_store_and_its_forwarded_value_once() {
    let stats = check(
        r#"act ask:
    our get: () -> int
my choose (f:[ask] _) = catch f:
    ask::get (), k -> choose (k 10) + choose (k 20)
    x -> x
say: choose:
    my $xs = (0..<520).map: \i -> i*i
    my $s = 0
    my $n = 0
    for i in 0..<4:
        &xs[0] = $xs[0]+1
        &s = $s + $xs[0]
        if i == 2: &n = ask::get ()
    [$s+$n, $xs[0]]"#,
        "[20, 4, 30, 4]\n",
    );
    assert_eq!((stats.local_steps, stats.local_stops), (2, 1));
}

#[test]
fn the_original_store_error_precedes_speculative_reads_and_division() {
    use yu_core::effect::nominal::syntax::script::RunError;
    for (at, read, msg) in [
        ("i", "j", "index 1024 out of bounds for length 1024"),
        ("1023-i", "j", "index -1 out of bounds for length 1024"),
        ("0", "i", "index 1024 out of bounds for length 1024"),
    ] {
        let src = format!(
            r#"my $xs = (0..<1024).map \_ -> (1-1)
my $s = 0
say "start"
for i in 0..<1025:
    my j = {at}
    &xs[j] = i
    &s = $s + builtin::int_div $xs[{read}] (1024-i)
say $s"#
        );
        let (script, p) = Prelude::standard()
            .unwrap()
            .compile_cps_at(src.into(), None)
            .unwrap();
        let (mut reference, mut actual) = (Vec::new(), Vec::new());
        for result in [
            script
                .run_with_host(&mut reference, 65536, Host::Preview)
                .map(drop),
            p.run_to(&mut actual, 65536),
        ] {
            assert!(
                matches!(result, Err(RunError::Abort(ref m)) if m.as_ref() == msg),
                "{at} {read} {result:?}"
            );
        }
        assert_eq!(reference, b"start\n");
        assert_eq!(actual, reference);
    }
}

#[test]
fn sparse_writes_survive_expansion_into_a_strided_destination() {
    let stats = check(
        r#"my run () =
    my $xs = (0..<1024).map \_ -> (9-2)
    my old = $xs
    my $s = 0
    for i in 0..<3:
        &xs[i] = i
        &s = $s + $xs[i]
    my middle = $xs
    for i in 1..2:
        for j in i..3: &xs[j*2] = i
    say: ($s, old[1], middle[2], $xs[1], $xs[2], $xs[4], $xs[6])
run ()"#,
        "(3, 7, 2, 1, 1, 2, 2)\n",
    );
    assert_eq!((stats.local_steps, stats.local_stops), (3 + 2 + 5, 0));
    assert_eq!(stats.certified_steps, 1024);
}

#[test]
fn a_first_patch_is_observed_by_the_native_suffix_and_not_the_snapshot() {
    let src = r#"my run () =
    my $xs = (0..<1024).map \_ -> (9-2)
    my saved = $xs
    my $s = 0
    for i in 0..<32772:
        my j = builtin::int_mod i 2
        &xs[j] = $xs[j]+1
        &s = $s + $xs[j] - saved[j]
    say: ($s, $xs[0], saved[0])
run ()"#;
    let p = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    let (out, stats) = p.observe(65536).unwrap();
    let n = 32772 / 2;
    assert_eq!(out, format!("({}, {}, 7)\n", n * (n + 1), n + 7).as_bytes());
    assert_eq!(p.run(65536).unwrap(), out);
    assert_eq!((stats.local_steps, stats.local_stops), (32772, 0));
    let native = cfg!(all(feature = "jit", target_pointer_width = "64"));
    assert_eq!(stats.certified_steps, 1024);
    assert_eq!(stats.local_native_steps, if native { 32771 } else { 0 });
}

#[test]
fn boolean_branches_read_the_pending_bit() {
    let stats = check(
        r#"my $bits = (0..<520).map: \_ -> false
my $s = 0
for i in 0..<6:
    my j = builtin::int_mod i 2
    &bits[j] = i < 3
    if $bits[builtin::int_mod i 3]: &s += i
say: ($s, $bits[0], $bits[1])"#,
        "(4, false, false)\n",
    );
    assert_eq!((stats.local_steps, stats.local_stops), (6, 0));
}

#[cfg(all(feature = "jit", target_pointer_width = "64"))]
#[test]
fn a_hot_plan_rebinds_the_array_and_rechecks_its_exit_and_bounds() {
    use yu_core::effect::nominal::syntax::script::RunError;
    let lib = Prelude::standard().unwrap();
    let program = |n, stop, delta, add| {
        let src = format!(
            r#"my run n stop delta =
    my $xs = (0..<n).map \_ -> (0-1)
    my $s = 0
    for i in 0..<4096:
        if i == stop: last
        my k = builtin::int_mod i 9
        &xs[k] = $xs[k]+delta
        &s = $s + $xs[builtin::int_mod i 7] + {add}
    ($s, $xs[0])
say: run {n} {stop} {delta}"#
        );
        lib.compile_cps_program_at(src.into(), None).unwrap()
    };
    let a = program(1024, 4096, 1, 17);
    let expected = a.observe(65536).unwrap().0;
    // Small completed prefixes do not register a plan on their own.
    let short = program(520, 128, 2, 17);
    let short_expected = short.observe(65536).unwrap().0;
    for _ in 0..65 {
        let (out, report) = short.evaluate_ssa(65536).unwrap();
        assert_eq!(out, short_expected);
        assert_eq!(report.local_native_steps, 0);
    }
    for native in [0, 0, 4095] {
        let (out, report) = a.evaluate_ssa(65536).unwrap();
        assert_eq!(out, expected);
        assert_eq!(report.local_native_steps, native);
        assert_eq!(report.local_steps, 4096);
    }
    // A different program supplies a dense column and a shorter prefix.
    let (out, report) = short.evaluate_ssa(65536).unwrap();
    assert_eq!(out, short_expected);
    assert_eq!(report.local_native_steps, 128);
    assert_eq!(short.observe(65536).unwrap().1.local_native_steps, 0);

    // A literal baked into the plan must select a different entry.
    let other = program(520, 512, 1, 19);
    let (out, report) = other.evaluate_ssa(65536).unwrap();
    assert_eq!(out, other.observe(65536).unwrap().0);
    assert_eq!(report.local_native_steps, 0);

    let too_short = program(5, 512, 1, 17);
    let err = too_short.run_to(&mut Vec::new(), 65536).unwrap_err();
    assert!(
        matches!(err, RunError::Abort(ref m) if m.as_ref() == "index 5 out of bounds for length 5"),
        "{err:?}"
    );
}

#[cfg(all(feature = "jit", target_pointer_width = "64"))]
#[test]
fn work_before_the_first_large_window_counts_once() {
    let src = r#"my run n =
    my $xs = (0..<520).map: \i -> i*i
    for i in 0..<n:
        my k = builtin::int_mod i 11
        &xs[k] = $xs[k]+1
    $xs[0]
say: (run 128, run 128, run 3968, run 3967, run 1, run 512)"#;
    let p = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    let (expected, trace) = p.observe(65536).unwrap();
    assert_eq!(trace.local_native_steps, 0);
    let (out, report) = p.evaluate_ssa(65536).unwrap();
    assert_eq!(out, expected);
    // Before the one-item call the count is 8191. A missed or doubled
    // prefix changes which call first enters the compiled function.
    assert_eq!(report.local_steps, 8192 + 512);
    assert_eq!(report.local_native_steps, 512);
}
