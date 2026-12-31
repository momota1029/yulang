//! The observed VM deliberately keeps the old instruction-by-instruction
//! suffix. Compare its answer to each branch of the ordinary execution.
use super::*;

const CHOOSE: &str = r#"act ask:
    our get: () -> int
my choose (f:[ask] _) = catch f:
    ask::get (), k -> choose (k 10) + choose (k 20)
    x -> x
say: choose:
"#;

fn shots(body: &str, expected: &str) -> Report {
    let src = format!("{CHOOSE}{body}");
    let trace = check(&src, expected);
    assert_eq!(trace.resumed_steps, 0);
    let p = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    let (out, report) = p.evaluate_ssa(65536).unwrap();
    assert_eq!(out, expected.as_bytes());
    assert_eq!(trace.local_steps, report.local_steps - report.resumed_steps);
    report
}

#[test]
fn nested_shots_share_only_the_completed_prefix() {
    let r = shots(
        r#"    my $xs = (0..<520).map: \i -> i*i
    for i in -4..15:
        &xs[0] = $xs[0]+i
        my mid = $xs
        if i == -2: &xs[0] = mid[0]+ask::get ()
        if i == 5: &xs[0] = mid[0]+ask::get ()
    [$xs[0]]"#,
        "[130, 140, 140, 150]\n",
    );
    // Two branches reach -1..4. Each then splits again at 5.
    assert_eq!(r.resumed_steps, 2 * 6 + 4 * 10);
    assert_eq!(r.local_steps, 2 + r.resumed_steps);
}

#[test]
fn the_first_item_can_suspend_and_only_one_reply_may_fit() {
    let r = shots(
        r#"    my $s = 0
    for i in 0..<32:
        if i == 0:
            my v = ask::get ()
            if v == 20: &s = 9223372036854775808
            else: &s = v
        else: &s += i
    [$s]"#,
        "[506, 9223372036854776304]\n",
    );
    assert_eq!((r.local_steps, r.resumed_steps), (31, 31));
}

#[test]
fn an_open_range_crosses_the_word_limit_after_resuming() {
    let r = shots(
        r#"    my $n = 0
    my $x = 0
    for i in 9223372036854775792..:
        if $n == 17: last
        &n += 1
        &x = i
        if $n == 2: &x = ask::get ()
    [$n, $x]"#,
        "[17, 9223372036854775808, 17, 9223372036854775808]\n",
    );
    assert_eq!((r.local_steps, r.resumed_steps), (1 + 2 * 14, 2 * 14));
}

#[test]
fn native_rebinds_a_replacement_range_at_the_next_index() {
    let src = format!(
        "{CHOOSE}{}",
        r#"    my $xs = (0..<33004).map: \i -> i*i
    my $delta = 1
    for i in 0..<33004:
        &xs[i] = i+$delta
        if i == 2:
            &delta = ask::get ()
            &xs = [..(0..<33004)]
    [$xs[2], $xs[3], $xs[33003]]"#
    );
    let p = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    let (out, r) = p.evaluate_ssa(65536).unwrap();
    assert_eq!(out, b"[2, 13, 33013, 2, 23, 33023]\n");
    assert_eq!(p.observe(65536).unwrap().0, out);
    assert_eq!(r.resumed_steps, 2 * 33001);
    assert_eq!(r.local_steps, 2 + r.resumed_steps);
    if cfg!(all(feature = "jit", target_pointer_width = "64")) {
        // A portable store on each new lazy range precedes native entry.
        assert_eq!(r.local_native_steps, 2 + 2 * 33000);
    }
}

#[test]
fn adjacent_requests_each_keep_their_own_retry_budget() {
    let r = shots(
        r#"    my $n = 0
    for i in 1..20:
        &n += i
        if i == 3: &n += ask::get ()
        if i == 4: &n += ask::get ()
    [$n]"#,
        "[230, 240, 240, 250]\n",
    );
    assert_eq!(r.resumed_steps, 4 * 16);
    assert_eq!(r.local_steps, 2 + r.resumed_steps);
}
