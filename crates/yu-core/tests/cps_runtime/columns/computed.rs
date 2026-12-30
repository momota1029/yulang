//! Checked subscripts and short inner reductions.
use super::*;

#[test]
fn calculated_subscripts_check_each_row_and_rebind_the_divisor() {
    let report = check(
        r#"my xs = (0..<64).map: \i -> i+2
my run m = (0..<513).fold 0 \s i -> s+xs[std::int::mod i m]
say: (run 5,run 64,run 6)
say: (0..<1024).fold 0 \s i ->
    my r = std::int::mod (std::int::div i 16) 8
    s+xs[r*8 + std::int::mod i 8]
say: (0..<1000).fold 0 \s i ->
    my j = std::int::mod i 64
    s+xs[j]+j"#,
        "(2049, 17154, 2304)\n34304\n64040\n",
    );
    assert!(report.grouped_steps >= 3 * 513 + 1024 + 1000);
}

#[test]
fn computed_subscript_failure_replays_the_guard_in_original_order() {
    check(
        r#"my xs = (0..<64).map: \i -> i+2
say: (0..<512).fold 0 \s i ->
    if i < 64: s+xs[std::int::mod i 65]
    else: s
my $end = 0
for i in 0..<999:
    if xs[std::int::mod i 65] > 20:
        &end = i
        last
say $end"#,
        "2144\n19\n",
    );
    let src = r#"my xs = (0..<64).map: \i -> i
say: (0..<512).map: \i -> xs[std::int::mod i 65]"#;
    let p = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    assert_eq!(
        p.run(64),
        Err(RuntimeError::Abort(
            "index 64 out of bounds for length 64".into()
        ))
    );
}

#[test]
fn separate_nested_seeds_keep_operation_order_and_row_boundaries() {
    let report = check(
        r#"say: (0..<73).fold 7 \t i -> t+((0..<129).fold 0 \s k -> s+i*k)
say: (0..<73).fold 3 \t i -> ((0..<10).fold 5 \s k -> s-i+k)-t
say: (0..<73).fold 1.0e16 \t i -> t+((0..<9).fold 0.0 \s k -> s+1.0)"#,
        "21696775\n-313\n10000000000000584.0\n",
    );
    assert!(report.grouped_steps >= 73 * (129 + 10 + 9));
}

#[test]
fn strict_helpers_pass_the_current_byte_buffer_and_keep_short_circuiting() {
    let report = check(
        r#"my count (s: str) =
    my b = std::text::str::to_bytes s
    (0..<b.len).fold 0 \total i ->
        my x = std::text::bytes::index_raw b i
        if x == 97 or x == 101 or x == 105 or x == 111 or x == 117: total+1 else: total
say: count ("aeé🌷".repeat 64)
say: count ("uoix".repeat 128)
say: count """#,
        "128\n384\n0\n",
    );
    assert!(report.grouped_steps >= 1024);
}

#[test]
fn a_short_fold_uses_each_position_and_keeps_the_direction_of_subtraction() {
    let report = check(
        r#"my xs = (0..<260).map \i -> i
my ys = (0..<256).map \i -> (0..<5).fold 2 \s k -> xs[i+k]-s
say: (ys[0], ys[255], ys.fold 0 \s v -> s+v)"#,
        "(0, 255, 32640)\n",
    );
    // Only the 256 outer items require an indexed traversal.
    assert_eq!(report.grouped_steps, 256);
}

#[test]
fn an_unused_inner_operation_can_still_fail_on_a_later_turn() {
    let src = r#"my xs = (0..<260).map \i -> i
say: (0..<256).map \i ->
    (0..<5).fold 0 \s k ->
        my d = std::int::div i (3-k)
        s+xs[i+k]"#;
    let p = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    let expected = RuntimeError::Abort("division by zero".into());
    assert_eq!(p.run(64).unwrap_err(), expected);
    assert_eq!(p.observe(64).unwrap_err(), expected);
}

#[test]
fn scalar_inputs_can_change_between_short_reductions_and_need_wide_arithmetic() {
    check(
        r#"my at (xs: list int) i = xs[i]
my xs = (0..<517).map \i -> i
my ys = (0..<512).map \i -> (0..<5).fold i \s k -> s+at xs (i+k)
say: (ys[0], ys[511])
say: (0..<512).fold 9223372036854775806 \s i -> s+at xs i"#,
        "(10, 3076)\n9223372036854906622\n",
    );
}
