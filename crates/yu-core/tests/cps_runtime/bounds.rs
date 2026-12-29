//! Range representation and omitted silent iterations have independent
//! preconditions. Compare each with the ordinary checked interpreter.
use super::*;

#[test]
fn numeric_checks_can_use_every_value_without_dropping_effects() {
    let t = check(
        r#"my finite(x: float) = x-x == 0.0
my xs = (0..<513).map: \i -> 0.125*i
for x in xs:
    if not finite x: builtin::abort "not finite"
for x in xs:
    if x==3.0: say x
say xs[512]"#,
        "3.0\n64.0\n",
    );
    assert_eq!(t.checked_steps, 513);
}

#[test]
fn failed_numeric_checks_keep_the_first_diagnostic_and_the_prefix() {
    use yu_core::effect::nominal::syntax::script::RunError;
    let src = r#"my xs = (0..<520).map: \i -> if i==269: 0.0/0.0 else: 1.0*i
say 8
for x in xs:
    if not (x-x==0.0): builtin::abort "not finite"
    if x>410.0: builtin::abort "late"
say 9"#;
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
            matches!(result, Err(RunError::Abort(message)) if message.as_ref() == "not finite")
        );
    }
    assert_eq!(reference, b"8\n");
    assert_eq!(actual, reference);
}

#[test]
fn short_axes_keep_their_exact_length() {
    let t = check(
        r#"my axis n =
    my ids = (0..<n).fold []: \s i -> s+[i]
    for i in ids:
        if i<0 or not (i<n): builtin::abort "bad index"
    say ids
axis 0
axis 1
axis 2
axis 4"#,
        "[]\n[0]\n[0, 1]\n[0, 1, 2, 3]\n",
    );
    assert_eq!(t.range_elements, 6);
    assert_eq!(t.silent_steps, 6);
}

#[test]
fn a_captured_translation_survives_two_bound_checks() {
    let t = check(
        r#"my validate i n =
    if i < 0 or not (i < n): builtin::abort "bad index"
my run offset =
    my ids = (3..<67).fold []: \s i -> s+[i-3]
    my shifted = ids.map: \i -> offset+i
    for i in shifted: validate i 200
    say (shifted[0], shifted[63], builtin::length shifted)
run 12
run 110"#,
        "(12, 75, 64)\n(110, 173, 64)\n",
    );
    assert!(t.range_elements >= 256);
    assert_eq!(t.silent_steps, 128);
}

#[test]
fn the_endpoints_do_not_prove_a_translation_or_a_silent_loop() {
    let t = check(
        r#"my xs = (0..<40).map: \i -> if i==17: 100 else: i
my ys = (0..<40).fold [99]: \a i -> a+[i]
my zs = (0..<40).fold []: \a i -> a+[i+i]
say (xs[17],ys[17],zs[17])
for i in 0..<40:
    if i==15: say i
for i in 0..<40:
    if i==16: last
    if i==7: say i"#,
        "(100, 16, 34)\n15\n7\n",
    );
    assert_eq!(t.range_elements + t.silent_steps, 0);
}

#[test]
fn a_possible_error_in_the_interior_keeps_the_first_failure() {
    use yu_core::effect::nominal::syntax::script::RunError;
    let src = r#"my step i =
    if i==28: builtin::abort "first"
    if i==34: builtin::abort "second"
say 10
for i in 0..<90: step i
say 20"#;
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
        assert!(matches!(result, Err(RunError::Abort(message)) if message.as_ref() == "first"));
    }
    assert_eq!(reference, b"10\n");
    assert_eq!(actual, reference);
}

#[test]
fn an_overflowing_bound_keeps_all_exact_values() {
    let t = check(
        r#"my shifted off = (0..<20).map: \i -> i+off
my xs = shifted 9223372036854775791
say (xs[16],xs[17],xs[19])"#,
        "(9223372036854775807, 9223372036854775808, 9223372036854775810)\n",
    );
    assert_eq!(t.range_elements, 0);
}

#[test]
fn short_finite_checks_validate_every_visible_word_before_skipping() {
    let src = r#"my finite(x: float) = x-x == 0.0
my run(xs: list float) =
    for x in xs:
        if not finite x: say 7
    say 9
run [0.0,-0.0,1e308,-1e308,1.0,2.0,3.0,4.0,5.0]
run [0.0,-0.0,1e308,-1e308,0.0/0.0,2.0,3.0,4.0,5.0]"#;
    let t = check(src, "9\n7\n9\n");
    assert_eq!(t.checked_steps, 9);
}

#[test]
fn constant_results_retain_length_and_element_type() {
    let t = check(
        r#"my fill n v = (0..<n).map: \_ -> v
say: fill 0 5
say: fill 1 8
say: fill 4 (-9223372036854775808)
say: fill 3 (-0.0)
say: fill 4 true
say: (2..<5).map: \i -> i<5
say: (0..<5).fold []: \a i -> a+[9]"#,
        "[]\n[8]\n[-9223372036854775808, -9223372036854775808, -9223372036854775808, -9223372036854775808]\n[-0.0, -0.0, -0.0]\n[true, true, true, true]\n[true, true, true]\n[9, 9, 9, 9, 9]\n",
    );
    assert_eq!(t.certified_steps, 19);
    assert_eq!(t.range_elements, 0);
}

#[test]
fn repeating_a_result_must_still_preserve_each_callback_effect() {
    check(
        r#"my f i =
    say i
    3
say: (3..<6).map f
say: (0..<4).map: \i -> if i == 1: 8 else: 3
say: (2..<5).map: \_ -> 9223372036854775808"#,
        "3\n4\n5\n[3, 3, 3]\n[3, 8, 3, 3]\n[9223372036854775808, 9223372036854775808, 9223372036854775808]\n",
    );
}
