//! Keep sends and ordered memory in the same private iteration.
use super::*;

const UNIT: &str = r#"act ask:
    our get: () -> int
my choose (f:[ask] _) = catch f:
    ask::get (), k -> choose (k 10)
    x -> x
say: choose:
"#;

#[test]
fn a_stateless_handler_reads_the_intermediate_array_at_every_request() {
    let src = format!(
        "{UNIT}{}",
        r#"    my $xs = (0..<1024).map \_ -> (1-1)
    my $n = 0
    for i in 0..<128:
        &xs[0] = $xs[0]+1
        my middle = $xs
        &xs[0] = $xs[0]+2
        if builtin::int_mod i 1 == 0: &n += ask::get () + middle[0]
    $xs[0]+$n"#
    );
    let r = trial(&src, "26176\n");
    assert_eq!((r.ssa_steps, r.ssa_requests, r.local_steps), (128, 128, 0));
    let later = src.replace("builtin::int_mod i 1 == 0", "i > 2");
    let r = trial(&later, "26134\n");
    assert_eq!((r.ssa_steps, r.ssa_requests, r.local_steps), (128, 125, 0));
}

#[test]
fn a_unit_request_can_also_advance_a_real_handler_state() {
    let r = trial(
        r#"act ask:
    our get: () -> int
my run n =
    my $s = 0
    for i in 0..<n:
        &s += ask::get ()
    $s
my count(x: [ask] _, n: int) = catch x:
    ask::get (), k -> count(k n, n+1)
    v -> (v,n)
say: count(run 128, 5)"#,
        "(8768, 133)\n",
    );
    assert_eq!((r.ssa_steps, r.ssa_requests), (128, 128));
}

#[test]
fn a_stateless_choice_can_stop_without_installing_another_handler() {
    let r = trial(
        r#"act ask:
    our get: int -> int
my run n =
    my $s = 0
    for i in 0..<n:
        &s += ask::get i
    $s
my choose (x:[ask] _) = catch x:
    ask::get v, k -> if v < 71: choose (k (v+1)) else: v
    ans -> ans
say: choose (run 128)"#,
        "71\n",
    );
    assert_eq!((r.ssa_steps, r.ssa_requests, r.ssa_stops), (72, 72, 1));
}

#[test]
fn a_write_on_one_edge_cannot_supply_a_value_after_the_join() {
    let src = format!(
        "{UNIT}{}",
        r#"    my $a = [3]
    my $s = 0
    for i in 0..<100:
        if i < 30: &a[0] = 7
        my old = $a
        &a[0] = 2
        &s += old[0]+ask::get ()
    $s"#
    );
    // The false edge sees 2, never a stale 7 from the true edge.
    let r = trial(&src, "1350\n");
    assert_eq!(r.ssa_steps, 0);
}

#[test]
fn overflow_in_a_reply_consumer_replays_neither_stores_nor_requests_twice() {
    let src = format!(
        "{UNIT}{}",
        r#"    my $xs = [0]
    my $s = 9223372036854775700
    for i in 0..<100:
        &xs[0] = $xs[0]+1
        my saved = $xs
        &xs[0] = $xs[0]+1
        &s += ask::get () + saved[0]
    ($xs[0], $s)"#
    );
    let r = trial(&src, "(200, 9223372036854786700)\n");
    assert_eq!((r.ssa_steps, r.ssa_requests, r.ssa_rollbacks), (0, 0, 1));
}

#[test]
fn forwarding_a_saved_element_keeps_the_original_write_check() {
    use yu_core::effect::nominal::syntax::script::RunError;
    let src = format!(
        "{UNIT}{}",
        r#"    my $a = [0, 0]
    my $n = 0
    for i in 0..<128:
        &a[i] = i
        my old = $a
        &a[0] = 42
        &n += old[i] + ask::get ()
    $n"#
    );
    let p = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    let mut out = Vec::new();
    let error = p.run_to(&mut out, 65536).unwrap_err();
    assert!(
        matches!(error, RunError::Abort(ref msg) if msg.as_ref()=="index 2 out of bounds for length 2"),
        "{error:?}"
    );
    assert!(out.is_empty());
}

#[test]
fn a_saved_index_must_match_both_the_array_and_the_version() {
    let src = format!(
        "{UNIT}{}",
        r#"    my $a = [0, 3]
    my $b = [4, 0]
    my $n = 0
    for i in 0..<128:
        &a[0] = i
        &b[1] = i+1
        my old = $a
        &a[1] = 7
        &n += old[1] + ask::get ()
    $n"#
    );
    // 128 replies, the initial 3, then 127 copies of 7.
    let r = trial(&src, "2172\n");
    assert_eq!(r.ssa_steps, 0);
}

#[test]
fn alternating_one_and_two_replies_rechecks_the_live_installation() {
    let r = trial(
        r#"act ask:
    our get: () -> int
my run n =
    my $s = 0
    for i in 0..<n:
        if i == 5: &s += ask::get ()
        else: &s += i
    $s
my fixed (f:[ask] _) = catch f:
    ask::get (), k -> fixed (k 10)
    x -> x
my both (f:[ask] _) = catch f:
    ask::get (), k -> both (k 10) + both (k 20)
    x -> x
say: fixed (run 128)
say: both (run 128)
say: fixed (run 128)"#,
        "8133\n16276\n8133\n",
    );
    assert_eq!((r.ssa_steps, r.ssa_requests), (256, 2));
    assert_eq!((r.local_steps, r.resumed_steps), (5 + 2 * 122, 2 * 122));
}
