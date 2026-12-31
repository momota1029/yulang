//! The register window must either finish the same call as the ordinary
//! machine or give it back the exact instruction that still needs work.
use super::*;
use yu_core::effect::nominal::syntax::script::RunError;

#[test]
fn recursive_division_and_remainder_keep_their_sign_and_call_counts() {
    let expected: i64 = (1_i64..=100).map(|n| n / -7 + (-n) % 13).sum();
    let stats = check(
        r#"my checksum (n:int) (acc:int):int =
    if n == 0: acc
    else: checksum (n - 1) (acc + std::int::div n (-7) + builtin::int_mod (-n) 13)
say: checksum 100 0"#,
        &format!("{expected}\n"),
    );
    assert!(stats.direct >= 101);
    assert_eq!(stats.primitives, 200);
    assert_eq!(stats.expansions, 0);
}

#[test]
fn a_widening_quotient_restores_each_return_address() {
    for (op, expected) in [("div", "9223372036854775811"), ("mod", "3")] {
        let stats = check(
            &format!(
                r#"my f (n:int) (x:int):int =
    if n == 0: std::int::{op} x (-1)
    else: f (n - 1) x + 1
say "before"
say: f 3 (-9223372036854775808)"#
            ),
            &format!("before\n{expected}\n"),
        );
        assert_eq!(stats.expansions, 1);
        assert_eq!(stats.primitives, 1);
    }
}

#[test]
fn zero_divisor_keeps_the_committed_output() {
    for op in ["div", "mod"] {
        let src = format!(
            r#"my f (n:int):int =
    if n == 0: builtin::int_{op} 23 n
    else: f (n - 1) + 1
say "before"
say: f 3
say "after""#
        );
        let p = Prelude::standard()
            .unwrap()
            .compile_cps_program_at(src.into(), None)
            .unwrap();
        let mut out = Vec::new();
        assert!(
            matches!(p.run_to(&mut out, 65536), Err(RunError::Abort(m)) if m.as_ref() == "division by zero")
        );
        assert_eq!(out, b"before\n");
        assert_eq!(
            p.observe(65536).unwrap_err(),
            RuntimeError::Abort("division by zero".into())
        );
    }
}

#[test]
fn binary64_formals_constants_and_mixed_operands_share_the_same_rounding() {
    let stats = check(
        r#"my walk (n:int) (x:float) =
    if n == 0: x
    else: walk (n - 1) (0.5 * x + 1)
say: walk 5 6.0"#,
        "2.125\n",
    );
    assert!(stats.direct >= 6);
    assert_eq!(stats.expansions, 0);

    let stats = check(
        r#"my large (n:int) (x:float) =
    if n == 0: x + 9007199254740993
    else: large (n - 1) (x + 1.0)
say: large 2 (-9007199254740992.0)"#,
        "2.0\n",
    );
    assert_eq!(stats.expansions, 1);
}

#[test]
fn local_calls_snapshot_the_previous_parameters_before_swapping() {
    let stats = check(
        r#"my run count = {
    my switch n a b = if n == 0: a else: switch (n - 1) b a
    switch count 7 13
}
say: run 11"#,
        "13\n",
    );
    assert!(stats.direct >= 12);
    assert_eq!(stats.expansions, 0);
    // The wrapper enters switch in tail position, followed by eleven swaps.
    assert_eq!(stats.tails, 12);
}

#[test]
fn local_siblings_only_share_bare_function_entries_without_captures() {
    let stats = check(
        r#"my run count = {
    my left n = if n == 0: 7 else: right (n - 1)
    my right n = if n == 0: 13 else: left (n - 1)
    left count
}
say: run 11"#,
        "13\n",
    );
    assert!(stats.direct >= 12);
    assert_eq!(stats.expansions, 0);
    check(
        r#"my run a b = {
    my left n = if n == 0: a else: right (n - 1)
    my right n = if n == 0: b else: left (n - 1)
    left 11
}
say: run 7 13"#,
        "13\n",
    );
}

#[test]
fn a_primitive_reached_through_a_forwarder_preserves_the_depth_budget() {
    let src = r#"my divide x y = builtin::int_div x y
my f n = if n == 0: divide 17 5 else: f (n - 1) + 1
say: f 3"#;
    check_depth(src, b"6\n");
}

fn check_depth(src: &str, expected: &[u8]) {
    let (script, p) = Prelude::standard()
        .unwrap()
        .compile_cps_at(src.into(), None)
        .unwrap();
    for depth in 1..=8 {
        let mut out = Vec::new();
        match script.run_with_host(&mut out, depth, Host::Preview) {
            Ok(_) => {
                assert_eq!(out, expected);
                assert_eq!(p.run(depth).unwrap(), out);
                assert_eq!(p.observe(depth).unwrap().0, out);
            }
            Err(RunError::Timeout) => {
                assert_eq!(p.run(depth), Err(RuntimeError::Depth));
                assert_eq!(p.observe(depth).unwrap_err(), RuntimeError::Depth);
            }
            Err(e) => panic!("{e:?}"),
        }
    }
}

#[test]
fn the_first_callback_after_a_recursive_step_still_gets_its_guard() {
    let stats = check(
        r#"act ask:
    our get: () -> int
my outer(x:[_] _) = catch x: ask::get(), k -> k 7
my inner(x:[_] _) = catch x: ask::get(), k -> k 30
my read x = ask::get()
my hidden g = inner (g 1)
my run n = if n == 0: hidden read else: run (std::int::div n 2)
say: outer (run 9)"#,
        "7\n",
    );
    assert!(stats.direct > 0);
    assert_eq!(stats.expansions, 1);
}

#[test]
fn both_arms_of_an_integer_branch_preserve_recursive_results() {
    let stats = check(
        r#"our branch(n:int):int =
    if n > 1: branch (n - 2) - branch (n - 1)
    else: n
say: branch 8"#,
        "-21\n",
    );
    assert_eq!(stats.expansions, 0);
    assert_eq!(stats.direct, 67);
}

#[test]
fn a_wide_product_restores_the_other_pending_operands() {
    let stats = check(
        r#"our product(n:int):int = if n == 0: 1 else: n * product (n - 1)
say: product 22"#,
        "1124000727777607680000\n",
    );
    assert!(stats.expansions > 0);
}

#[test]
fn a_leaf_still_costs_a_call_even_when_its_result_is_immediate() {
    let src = r#"our leaves(n:int):int =
    if n < 2: 1
    else: leaves (n - 1) + leaves (n - 2)
say: leaves 6"#;
    check_depth(src, b"13\n");
}

#[test]
fn recursive_arguments_can_cross_the_guard_in_either_direction() {
    check(
        r#"our rise(n:int):int =
    if n > 0: n
    else: rise (n + 1) + rise (n + 3)
say: rise (-4)"#,
        "17\n",
    );
    check_depth(
        r#"our fall(n:int):int =
    if n < 2: n
    else: fall (n - 5) - fall (n - 1)
say: fall 6"#,
        b"-2\n",
    );
}

#[test]
fn a_wide_join_uses_exact_integer_arithmetic() {
    let stats = check(
        r#"our grow(n:int):int =
    if n < 1: 2
    else: grow (n - 1) * grow (n - 1)
say: grow 4
say: grow 6"#,
        "65536\n18446744073709551616\n",
    );
    assert!(stats.expansions > 0);
}

#[test]
fn deep_binary_calls_still_use_the_machine_stack() {
    let src = r#"our walk(n:int):int =
    if n < 1: n
    else: walk (n - 1) + walk (n - 3)
say "before"
say: walk 100000"#;
    let program = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(src.into(), None)
        .unwrap();
    let mut out = Vec::new();
    assert!(matches!(
        program.run_to(&mut out, 10000),
        Err(RunError::Timeout)
    ));
    assert_eq!(out, b"before\n");
}

#[test]
fn wide_joins_return_to_the_original_caller_once() {
    check(
        r#"my square(n:int):int =
    if n < 1: 2
    else: square(n-1) * square(n-1)
my use_it (n:int):int = 5 + square n
say "begin"
say: use_it 6
say: square 7
say "end""#,
        "begin\n18446744073709551621\n340282366920938463463374607431768211456\nend\n",
    );
}

#[test]
fn a_short_writer_keeps_the_decimal_prefix_and_only_fails_one_invocation() {
    let src = "say: 0\nsay: (-9223372036854775808, [0, 9223372036854775807])\nsay: 42";
    let expected = "0\n(-9223372036854775808, [0, 9223372036854775807])\n42\n";
    let lib = Prelude::standard().unwrap();
    let (script, p) = lib.compile_cps_at(src.into(), None).unwrap();
    let mut reference = Vec::new();
    script
        .run_with_host(&mut reference, 128, Host::Preview)
        .unwrap();
    assert_eq!(reference, expected.as_bytes());

    let mut prefix = [0; 12];
    assert!(matches!(
        p.run_to(&mut prefix.as_mut_slice(), 128),
        Err(RunError::Io(e)) if e.kind() == std::io::ErrorKind::WriteZero
    ));
    assert_eq!(prefix, reference[..prefix.len()]);
    let mut fresh = Vec::new();
    p.run_to(&mut fresh, 128).unwrap();
    assert_eq!(fresh, reference);
    assert_eq!(p.run(128).unwrap(), reference);
    assert_eq!(p.observe(128).unwrap().0, reference);
}
