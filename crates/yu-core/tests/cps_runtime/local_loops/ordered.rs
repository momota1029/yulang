//! Several indexed assignments are one restartable step. Saved values
//! keep the prefix that was visible when they were loaded.
use super::*;

#[test]
fn snapshots_and_dynamic_aliases_survive_the_native_suffix() {
    let src = r#"my run () =
    my $xs = (0..<1024).map \_ -> (9-2)
    my saved = $xs
    my $s = 0
    for i in 0..<32772:
        my j = builtin::int_mod i 2
        my k = builtin::int_mod i 3
        my old = $xs
        &xs[j] = $xs[j]+1
        my mid = $xs
        &xs[j] = $xs[j]+2
        my copy = mid
        &xs[k] = $xs[k]+4
        &s += 100*(copy[j]-old[j])+10*($xs[j]-mid[j])+$xs[k]-old[k]
    say: ($s, $xs[0], $xs[1], $xs[2], saved[0])
run ()"#;
    // Each item adds 124, plus 43 when the two indices coincide.
    let stats = check(&src.replace("32772", "6"), "(830, 24, 24, 15, 7)\n");
    assert_eq!((stats.local_steps, stats.local_stops), (6, 0));
    let p = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    let (out, stats) = p.observe(65536).unwrap();
    let n = 32772 / 6;
    let ab = 7 + 17 * n;
    let c = 7 + 8 * n;
    assert_eq!(
        out,
        format!("({}, {ab}, {ab}, {c}, 7)\n", 830 * n).as_bytes()
    );
    assert_eq!(p.run(65536).unwrap(), out);
    assert_eq!((stats.local_steps, stats.local_stops), (32772, 0));
    let native = cfg!(all(feature = "jit", target_pointer_width = "64"));
    assert_eq!(stats.local_native_steps, if native { 32771 } else { 0 });
}

#[test]
fn two_columns_can_share_storage_but_not_a_mutable_location() {
    let stats = check(
        r#"my update &a &b =
    for i in 0..<4:
        my old = $a
        &a[i] = $b[i]+10
        &b[i] = old[i]+1
        &a[i] = $a[i]+$b[i]
my $a = (0..<520).map: \i -> i*i
my $b = $a
my saved = $a
update &a &b
say: ($a[3], $b[3], saved[3])
update &a &a
say: ($a[3], $b[3], saved[3])"#,
        "(29, 10, 9)\n(60, 10, 9)\n",
    );
    assert_eq!((stats.local_steps, stats.local_stops), (4, 0));
}

#[test]
fn conditional_exits_commit_only_their_own_real_and_bit_stores() {
    let stats = check(
        r#"my $xs = (0..<520).map: \i -> i+0.0
my $bits = (0..<520).map: \_ -> false
for i in 0..<4:
    &xs[i] = $xs[i]+0.5
    if i < 2:
        &bits[i] = $xs[i] < 1.0
        if $bits[i]: &xs[i] = $xs[i]+4.0
say: ($xs[0], $xs[1], $xs[2], $bits[0], $bits[1])"#,
        "(4.5, 1.5, 2.5, true, false)\n",
    );
    assert_eq!((stats.local_steps, stats.local_stops), (4, 0));
}

#[test]
fn overflow_restarts_before_both_writes() {
    let stats = check(
        r#"my $xs = (0..<520).map: \i -> i*i
my $s = 9223372036854775804
for i in 0..<4:
    &xs[0] = $xs[0]+1
    &xs[1] = $xs[1]+$xs[0]
    &s = $s + $xs[0]
say: ($s, $xs[0], $xs[1])"#,
        "(9223372036854775814, 4, 11)\n",
    );
    assert_eq!((stats.local_steps, stats.local_stops), (2, 1));
}

#[test]
fn both_resumptions_keep_the_intermediate_version() {
    let stats = check(
        r#"act ask:
    our get: () -> int
my choose (f:[ask] _) = catch f:
    ask::get (), k -> choose (k 10) + choose (k 20)
    x -> x
say: choose:
    my $xs = (0..<520).map: \i -> i*i
    my $n = 0
    for i in 0..<4:
        &xs[0] = $xs[0]+1
        my middle = $xs
        &xs[0] = $xs[0]+2
        if i == 2: &n = ask::get () + middle[0]
    [$xs[0], $n]"#,
        "[12, 17, 12, 27]\n",
    );
    assert_eq!((stats.local_steps, stats.local_stops), (2, 1));
}

#[test]
fn a_fifth_store_declines_the_plan_without_losing_the_first_four() {
    let stats = check(
        r#"my $xs = (0..<520).map: \i -> i*i
for i in 0..<4:
    &xs[i] = $xs[i]+1
    &xs[i] = $xs[i]+2
    &xs[i] = $xs[i]+3
    &xs[i] = $xs[i]+4
    &xs[i] = $xs[i]+5
say: ($xs[0], $xs[3])"#,
        "(15, 24)\n",
    );
    assert_eq!(stats.local_steps, 0);
}

#[test]
fn repeated_subscripts_are_local_to_the_defining_branch() {
    let stats = check(
        r#"my $xs = (0..<520).map: \i -> i*i
my $s = 0
for i in 0..<1024:
    if i == 4: last
    if i < 2:
        &xs[i+1] = i*3
    else:
        &xs[i+1] = i*3+1
    my mid = $xs
    &xs[i+1] = $xs[i+1]+5
    &s += mid[i+1]+$xs[i+1]
say: ($s, $xs[2], $xs[4])"#,
        "(60, 8, 15)\n",
    );
    assert_eq!((stats.local_steps, stats.local_stops), (4, 1));
}

#[test]
fn integer_results_do_not_outlive_a_change_of_operand() {
    let stats = check(
        r#"my $xs = (0..<520).map: \i -> i*i
my $j = 0
for i in 0..<4:
    &xs[$j+1] = i+10
    &j += 1
    &xs[$j+1] = i+20
say: ($xs[1], $xs[2], $xs[4], $xs[5])"#,
        "(10, 11, 13, 23)\n",
    );
    assert_eq!((stats.local_steps, stats.local_stops), (4, 0));
}

#[test]
fn a_conditional_request_keeps_the_whole_loop_available_to_ssa() {
    let src = r#"act out:
    our give: int -> int
my loop_over n =
    my $xs = (0..<6889).map \_ -> (0-1)
    my $s = 0
    for i in 0..<n:
        &xs[0] = $xs[0]+1
        &xs[1] = $xs[0]+2
        if i == 2:
            my delta = out::give $xs[1]
            &s += delta
        else: &s += $xs[1]
    $s+$xs[0]
my total(x: [out] _, s: int) = catch x:
    out::give v, k -> total(k (v+1), s+v)
    ans -> ans+s
say: total(loop_over 2048, 0)"#;
    let stats = check(src, "2102276\n");
    assert_eq!((stats.local_steps, stats.local_stops), (2, 1));
    let p = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    let (answer, report) = p.evaluate_ssa(65536).unwrap();
    assert_eq!(answer, b"2102276\n");
    assert_eq!(report.local_steps, 0);
    assert_eq!(
        (report.ssa_steps, report.ssa_requests, report.ssa_rollbacks),
        (2048, 1, 0)
    );

    // Overflow in the handler, or just after computing its response.
    // Restart once, exposing neither the speculative send nor its stores.
    for (source, seed) in [
        (
            src.replace("2048, 0)", "2048, 9223372036854775807)"),
            i64::MAX,
        ),
        (
            src.replace("my $s = 0", "my $s = 9223372036854775800"),
            i64::MAX - 7,
        ),
    ] {
        let expected = format!("{}\n", i128::from(seed) + 2102276);
        check(&source, &expected);
        let p = Prelude::standard()
            .unwrap()
            .compile_cps_program_at(source.into(), None)
            .unwrap();
        let (out, r) = p.evaluate_ssa(65536).unwrap();
        assert_eq!(out, expected.as_bytes());
        assert_eq!(
            (
                r.local_steps - r.resumed_steps,
                r.ssa_steps,
                r.ssa_requests,
                r.ssa_rollbacks
            ),
            (2, 0, 0, 1)
        );
        // Only overflow in the handler leaves the loop accumulator
        // representable after the pending iteration finishes.
        assert_eq!(r.resumed_steps, if seed == i64::MAX { 2045 } else { 0 });
    }
}

#[test]
fn a_non_linear_handler_can_still_run_the_silent_prefix() {
    let src = r#"act ask:
    our get: int -> int
my choose (f:[ask] _) = catch f:
    ask::get v, k -> choose (k (v+10)) + choose (k (v+20))
    x -> x
say: choose:
    my $xs = (0..<520).map: \i -> i*i
    my $n = 0
    for i in 0..<128:
        &xs[0] = $xs[0]+1
        &xs[0] = $xs[0]+2
        if i == 125: &n = ask::get $xs[0]
    [$xs[0], $n]"#;
    let expected = "[384, 388, 384, 398]\n";
    let stats = check(src, expected);
    assert_eq!((stats.local_steps, stats.local_stops), (125, 1));
    let p = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    let (answer, report) = p.evaluate_ssa(65536).unwrap();
    assert_eq!(answer, expected.as_bytes());
    assert_eq!((report.local_steps, report.ssa_requests), (125, 0));
}
