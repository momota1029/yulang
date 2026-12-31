//! Compare the SSA evaluator with individual sends and the reference.
use super::*;

#[path = "ssa/plans.rs"]
mod plans;

#[path = "ssa/sequences.rs"]
mod sequences;

#[path = "ssa/callbacks.rs"]
mod callbacks;

#[path = "ssa/inner.rs"]
mod inner;

#[path = "ssa/float.rs"]
mod float;

#[cfg(all(feature = "jit", target_arch = "x86_64", target_os = "linux"))]
#[path = "ssa/promotion.rs"]
mod promotion;

#[cfg(all(feature = "jit", target_arch = "x86_64", target_os = "linux"))]
#[path = "ssa/reuse.rs"]
mod reuse;

fn trial(src: &str, answer: &str) -> Report {
    let (script, p) = Prelude::standard()
        .unwrap()
        .compile_cps_at(src.into(), None)
        .unwrap();
    let mut out = vec![];
    script
        .run_with_host(&mut out, 65536, Host::Preview)
        .unwrap();
    assert_eq!(out, answer.as_bytes());
    assert_eq!(p.observe(65536).unwrap().0, out);
    let (actual, report) = p.evaluate_ssa(65536).unwrap();
    assert_eq!(actual, out);
    report
}

#[test]
fn tuple_inputs_remain_bound_across_short_circuit_joins() {
    let r = trial(
        r#"my run n =
    my a = n-2047
    my $s = 0
    for i in 0..<n:
        for (x,y) in [(a,2),(3,4),(5,6),(7,8)]:
            if x < 6 and i > y: &s += x*i+y
    $s
say: run 2048"#,
        "18889522\n",
    );
    assert_eq!(r.ssa_steps, 2048);
}

#[test]
fn the_chosen_arm_consumes_one_continuation() {
    let r = trial(
        r#"act out:
    our give: int -> ()
my numbers n =
    for i in 0..<n: out::give (2*i+1)
my total(x: [out] _, s: int) = catch x:
    out::give v, k -> if v < 1500: total(k (), s+v) else: total(k (), s-v)
    _ -> s
say: total(numbers 2048, 0)"#,
        "-3069304\n",
    );
    assert_eq!(r.ssa_requests, 2048);
}

#[test]
fn handler_reply_and_local_cell_use_the_right_version() {
    let r = trial(
        r#"act out:
    our give: int -> int
my numbers n =
    my $a = 0
    for i in 0..<n:
        my delta = out::give (i+1)
        &a += delta
    $a
my total(x: [out] _, s: int) = catch x:
    out::give v, k -> total(k (s+1), s+v)
    ans -> ans+s
say: total(numbers 2048, 0)"#,
        "1433755648\n",
    );
    assert_eq!(r.ssa_requests, 2048);
}

#[test]
fn a_branch_may_skip_a_request_but_not_the_next_request() {
    let r = trial(
        r#"act out:
    our give: int -> ()
my numbers n =
    for i in 0..<n:
        if i < 100: out::give (i*3)
        out::give (i+2)
my total(x: [out] _, s: int) = catch x:
    out::give v, k -> total(k (), s+v)
    _ -> s
say: total(numbers 256, 0)"#,
        "48002\n",
    );
    assert_eq!(r.ssa_requests, 356);
}

#[test]
fn dropping_the_continuation_can_stop_but_repeating_it_needs_a_packet() {
    for (body, expected, requests) in [
        ("if v < 102: total(k (), s+v) else: s", "2601\n", 52),
        (
            "if v < 255: total(k (), s+v) else: total(k (), s)+total(k (), s)",
            "32258\n",
            0,
        ),
    ] {
        let src = format!(
            r#"act out:
    our give: int -> ()
my numbers n =
    for i in 0..<n: out::give (2*i+1)
my total(x: [out] _, s: int) = catch x:
    out::give v, k -> {body}
    _ -> s
say: total(numbers 128, 0)"#
        );
        let r = trial(&src, expected);
        assert_eq!(r.ssa_steps, requests);
        assert_eq!(r.ssa_requests, requests);
        assert_eq!(r.ssa_stops, usize::from(requests != 0));
    }
}

#[test]
fn overflow_after_previous_replies_discards_the_whole_private_state() {
    let r = trial(
        r#"act out:
    our give: int -> ()
my numbers n =
    for i in 0..<n:
        out::give 1
        out::give 1
my total(x: [out] _, s: int) = catch x:
    out::give v, k -> total(k (), s+v)
    _ -> s
say: total(numbers 128, 9223372036854775700)"#,
        "9223372036854775956\n",
    );
    assert_eq!(r.ssa_steps, 0);
    assert_eq!(r.ssa_requests, 0);
    assert_eq!(r.ssa_rollbacks, 1);
}

#[test]
fn an_untaken_branch_cannot_run_a_division_or_send() {
    let r = trial(
        r#"act out:
    our give: int -> ()
my numbers n =
    for i in 0..<n:
        if i > 0: out::give (std::int::div i i)
my total(x: [out] _, s: int) = catch x:
    out::give v, k -> total(k (), s+v)
    _ -> s
say: total(numbers 128, 0)"#,
        "127\n",
    );
    assert_eq!(r.ssa_requests, 127);
    assert_eq!(r.ssa_rollbacks, 0);
}

#[test]
fn branch_parameters_keep_float_bits() {
    let r = trial(
        r#"my run n =
    my a = 2.0
    my $s = 0.0
    for i in 0..<n:
        for (x,y) in [(a,2.0),(3.0,4.0)]:
            if x < y: &s += x+y
            else: &s += x*y
    $s
say: run 128"#,
        "1408.0\n",
    );
    assert_eq!(r.ssa_steps, 128);
}

#[test]
fn large_loops_run_with_the_same_continuation_edges() {
    let src = r#"act out:
    our give: int -> ()
my numbers n =
    for i in 0..<n:
        if i > 0: out::give (std::int::div i i)
my total(x: [out] _, s: int) = catch x:
    out::give v, k -> if v < 2: total(k (), s+v) else: total(k (), s-v)
    _ -> s
say: total(numbers 32768, 0)"#;
    let program = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    let (answer, r) = program.evaluate_ssa(65536).unwrap();
    assert_eq!(answer, b"32767\n");
    assert_eq!(r.ssa_steps, 32768);
    assert_eq!(r.ssa_requests, 32767);
    #[cfg(all(feature = "jit", target_arch = "x86_64", target_os = "linux"))]
    assert_eq!(r.ssa_native_steps, 32768);
}

#[test]
fn both_responses_and_updates_cross_the_inner_loop() {
    let r = trial(
        r#"act out:
    our give: int -> int
my numbers n =
    my $a = 0
    for i in 0..<n:
        for v in [i+1,i+3]:
            my delta = out::give v
            &a += delta
    $a
my total(x: [out] _, s: int) = catch x:
    out::give v, k -> if v < 1500: total(k (s+1), s+v) else: total(k (s-3), s-v)
    ans -> ans+s
say: total(numbers 2048, 0)"#,
        "3703119778\n",
    );
    assert_eq!(r.ssa_steps, 2048);
    assert_eq!(r.ssa_requests, 4096);
}

#[test]
fn a_stop_in_the_inner_loop_never_evaluates_the_reply_or_the_suffix() {
    // The final division would fail if the producer were resumed.
    // The two ordinary continuations return different values.
    for (n, limit, expected, _native) in [
        (256, 257, "14369\n", 0),
        (65536, 257, "14369\n", 0),
        (65536, 4095, "10531\n", 0),
        (65536, 4097, "10529\n", 1),
    ] {
        let src = format!(
            r#"act out:
    our give: int -> int
my numbers n =
    my $a = 7
    for i in 10..<(n+10):
        for v in [i*2-20,i*2-19]:
            my delta = out::give v
            &a += std::int::div delta (v-{limit})
    $a
my total(x: [out] _, s: int) = catch x:
    out::give v, k -> if v == {limit}: s*2+v else: if v < 120: total(k (s+1), s+v) else: total(k v, s-1)
    ans -> ans+s
say: total(numbers {n}, 3)+100"#
        );
        let r = trial(&src, expected);
        assert_eq!(r.ssa_stops, 1);
        assert_eq!(r.ssa_steps, limit / 2 + 1);
        assert_eq!(r.ssa_requests, limit + 1);
        assert_eq!(r.ssa_rollbacks, 0);
        #[cfg(all(feature = "jit", target_arch = "x86_64", target_os = "linux"))]
        assert_eq!(r.ssa_native_steps, _native);
    }
}

#[test]
fn early_stop_skips_compilation_and_outer_handler_still_handles_the_next_request() {
    let r = trial(
        r#"act out:
    our give: int -> ()
my numbers n =
    for i in 0..<n: out::give i
my total(x: [out] _, s: int) = catch x:
    out::give v, k -> if v < 2: s+v else: total(k (), s+v)
    _ -> s
my nested() =
    my result = total(numbers 65536, 31)
    out::give (result+1)
my collect(x: [out] _, s: int) = catch x:
    out::give v, k -> collect(k (), s+v)
    _ -> s
say: collect(nested(), 10)"#,
        "42\n",
    );
    assert_eq!(r.ssa_stops, 1);
    assert_eq!(r.ssa_steps, 1);
    assert_eq!(r.ssa_requests, 1);
    assert_eq!(r.ssa_native_steps, 0);
}

#[test]
fn overflow_in_stop_expression_restarts_before_the_first_request() {
    for (limit, start) in [(129, 9223372036854775600_i64), (2049, 9223372036854773680)] {
        let src = format!(
            r#"act out:
    our give: int -> ()
my numbers n =
    for i in 0..<n: out::give i
my total(x: [out] _, s: int) = catch x:
    out::give v, k -> if v < {limit}: total(k (), s+1) else: s+100
    _ -> s
say: total(numbers 65536, {start})"#
        );
        let r = trial(&src, "9223372036854775829\n");
        assert_eq!(r.ssa_rollbacks, 1);
        assert_eq!(r.ssa_stops, 0);
        assert_eq!(r.ssa_requests, 0);
    }
}

#[test]
fn protected_reentries_unwind_before_a_different_outer_operation() {
    let r = trial(
        r#"act out:
    our give: int -> ()
act audit:
    our record: int -> ()
my numbers n =
    for i in 0..<n: out::give i
my total(x: [out] _, s: int) = catch x:
    out::give v, k -> if v < 254: total(k (), s+v) else: s
    _ -> s
my nested() =
    my result = total(numbers 65536, 31)
    audit::record (result+1)
my collect(x: [audit] _, s: int) = catch x:
    audit::record v, k -> collect(k (), s+v)
    _ -> s
say: collect(nested(), 10)"#,
        "32173\n",
    );
    assert_eq!(r.ssa_steps, 255);
    assert_eq!(r.ssa_requests, 255);
    assert_eq!(r.ssa_stops, 1);
}

#[test]
fn two_possible_stops_do_not_enter_a_phantom_join() {
    let r = trial(
        r#"act out:
    our give: int -> ()
my numbers n =
    for i in 0..<n: out::give i
my total(x: [out] _, s: int) = catch x:
    out::give v, k -> if v < 0: s else: if v < 130: total(k (), s+v) else: s-v
    _ -> s
say: total(numbers 65536, 1)"#,
        "8256\n",
    );
    assert_eq!(r.ssa_steps, 131);
    assert_eq!(r.ssa_requests, 131);
    assert_eq!(r.ssa_stops, 1);
}

#[path = "ssa/pairs.rs"]
mod pairs;

#[path = "ssa/memory.rs"]
mod memory;

#[path = "ssa/dense.rs"]
mod dense;
