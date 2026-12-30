//! Reference and register machines agree on the complete output of each traversal.
use super::*;

#[test]
fn straight_line_calls_with_real_operands_can_enter_the_mixed_traversal() {
    let t = check(
        r#"my add a x = a+x
my xs = (0..<520).map: \i -> 0.25*i-64.0
my ys = xs.map: \x -> x*2
say (xs[1],ys[519])
say: ys.fold 0.0 add
say: (0..<520).fold 0.5 add"#,
        "(-63.75, 131.5)\n910.0\n134940.5\n",
    );
    assert!(t.grouped_steps >= 4 * 480);
}

#[test]
fn conditional_columns_keep_element_order_and_read_the_current_environment() {
    let mut expected = String::new();
    for k in [7_i64, -3] {
        let xs = (0..523)
            .map(|i| if i < 173 { k * i + 1 } else { i - k })
            .collect::<Vec<_>>();
        let acc = xs.iter().fold(42, |s, &x| x - s);
        expected.push_str(&format!("{xs:?}\n{acc}\n"));
    }
    let t = check(
        r#"my apply f =
    say: (0..<523).map: \x -> f x
    say: (0..<523).fold 42: \s x -> f x - s
my change k = \i -> if i<173: k*i+1 else: i-k
apply (change 7)
apply (change (-3))"#,
        &expected,
    );
    assert!(t.grouped_steps >= 4 * 480);
}

#[test]
fn a_conditional_recurrence_retains_the_accumulator_and_rounding_order() {
    let t = check(
        r#"my move x y = if x < y: x+0.25 else: x-0.5
my total n = (0..<n).fold 0.0: \s i -> move s 0.75
say: total 1025"#,
        "0.5\n",
    );
    assert!(t.grouped_steps > 960);
    let t = check(
        r#"my total f = (0..<1024).fold 1.0: \s i -> s+f i
my term i = if i<512: 1.0e20 else: -1.0e20
say: total term"#,
        &format!(
            "{}.0\n",
            (0..1024).fold(1.0, |a, i| if i < 512 { a + 1e20 } else { a - 1e20 })
        ),
    );
    assert!(t.grouped_steps > 960);
}

#[test]
fn the_state_can_be_used_only_by_a_guard() {
    let t = check(
        r#"my last_item n = (0..<n).fold 0: \s i ->
    if s<0: builtin::abort "negative"
    i
say: last_item 520"#,
        "519\n",
    );
    assert!(t.grouped_steps > 480);
}

#[test]
fn a_failed_tentative_block_restarts_at_the_first_uncommitted_item() {
    let t = check(
        r#"my total f = (0..<521).fold 0: \s i -> s+f i
my shift x = if x==511: 9223372036854775807 else: 1
say: total shift
my mapped f = (0..<521).map: \i -> f i + 1
my xs = mapped shift
say (xs[510], xs[511], xs[512], builtin::length xs)"#,
        "9223372036854776327\n(2, 9223372036854775808, 2, 521)\n",
    );
    assert_eq!((t.reduced, t.mapped), (511, 511));
    assert_eq!(t.grouped_steps, 0);
}

#[test]
fn speculation_does_not_expose_an_unselected_error() {
    let t = check(
        r#"my total k = (0..<520).fold 0: \s i ->
    if i<519: s+1 else: s+k*(i-519)
say: total 9223372036854775807"#,
        "519\n",
    );
    assert_eq!(t.reduced, 520);
}

#[test]
fn a_mixed_numeric_input_with_a_late_abort_keeps_the_first_diagnostic() {
    use yu_core::effect::nominal::syntax::script::RunError;
    let src = r#"my read x =
    if x==383: builtin::abort "first"
    if x==412: builtin::abort "second"
    0.5*x
my run f = (0..<513).map: \x -> f x
say 7
say: run read"#;
    let (script, p) = Prelude::standard()
        .unwrap()
        .compile_cps_at(src.into(), None)
        .unwrap();
    let (mut old, mut actual) = (Vec::new(), Vec::new());
    for r in [
        script.run_with_host(&mut old, 64, Host::Preview).map(drop),
        p.run_to(&mut actual, 64),
    ] {
        assert!(matches!(r, Err(RunError::Abort(m)) if m.as_ref()=="first"));
    }
    assert_eq!(old, b"7\n");
    assert_eq!(actual, old);
    // A materialized output of this size would exhaust ordinary heaps.
    let huge = src.replace("0..<513", "0..<1000000000");
    let p = Prelude::standard()
        .unwrap()
        .compile_cps_program_at(huge.into(), None)
        .unwrap();
    let mut output = Vec::new();
    assert!(matches!(p.run_to(&mut output, 64), Err(RunError::Abort(m)) if m.as_ref()=="first"));
    assert_eq!(output, old);
}

#[test]
fn long_maps_and_reductions_reuse_code_with_new_captures() {
    let mut expected = String::new();
    for k in [2_i64, -7] {
        let xs = (0..35017)
            .map(|i| if i < 10003 { k * i + 1 } else { i - k })
            .collect::<Vec<_>>();
        let total: i64 = xs.iter().map(|x| x * k).sum();
        expected.push_str(&format!(
            "({}, {}, {})\n{total}\n",
            xs[0], xs[10003], xs[35016]
        ));
    }
    let t = check(
        r#"my apply k =
    my f i = if i<10003: k*i+1 else: i-k
    my xs = (0..<35017).map: \i -> f i
    say (xs[0], xs[10003], xs[35016])
    say: xs.fold 0: \s x -> s+k*x
apply 2
apply (-7)"#,
        &expected,
    );
    assert!(t.grouped_steps > 135000);
    if cfg!(all(feature = "jit", target_pointer_width = "64")) {
        assert!(t.native_steps > 135000);
    } else {
        assert_eq!(t.native_steps, 0);
    }
}

#[test]
fn a_long_real_recurrence_stays_in_source_order() {
    let t = check(
        r#"my move x y = if x < y: x+0.25 else: x-0.5
my total n = (0..<n).fold 0.0: \s i -> move s 0.75
say: total 35000"#,
        "0.5\n",
    );
    assert!(t.grouped_steps > 34000);
    if cfg!(all(feature = "jit", target_pointer_width = "64")) {
        assert!(t.native_steps > 34000);
    }
}

#[test]
fn a_late_widening_discards_all_tentative_stores() {
    let t = check(
        r#"my apply f =
    my xs = (0..<33777).map: \i -> f i + 1
    say (xs[0], xs[33123], xs[33776], builtin::length xs)
my big i = if i==33123: 9223372036854775807 else: i
apply big"#,
        "(1, 9223372036854775808, 33777, 33777)\n",
    );
    assert_eq!(t.mapped, 33123);
    assert_eq!(t.grouped_steps, 0);
}

#[test]
fn long_thresholds_keep_the_seed_and_the_last_incomplete_batch() {
    let t = check(
        r#"my keep (xs:list int) k =
    xs.fold [99]: \a x -> if x < k: a+[x] else: a
my xs = (0..<35003).map: \i -> 35002-i
say: keep xs 4
say: keep xs 0
say: keep xs 2"#,
        "[99, 3, 2, 1, 0]\n[99]\n[99, 1, 0]\n",
    );
    assert!(t.grouped_steps > 3 * 34900, "{t:?}");
    #[cfg(all(feature = "jit", target_arch = "x86_64"))]
    if is_x86_feature_detected!("avx2") && is_x86_feature_detected!("popcnt") {
        // The map can still use native code.
        assert!(t.native_steps <= 35003, "{t:?}");
    }
}

#[test]
fn float_methods_use_the_receiver_and_argument_in_order_inside_a_traversal() {
    let t = diff(
        &Prelude::standard().unwrap(),
        r#"my xs = (1..520).map: \i -> 0.25*i-65.0
my calc (ds: list float) =
    my wave = ds.map: \x -> x.sin+x.cos+x.tan
    my roots = ds.map: \x -> x.sqrt
    say: (roots[1], roots[259], roots[263], wave[130])
    say: ds.fold 0.0 \s x -> s+x.atan2 (x-0.5)
    say: ds.fold 0.0 \s x -> s+x.pow 2.0
    say: ds.fold 0.0 \s x -> (s+x).round
    say: ds.fold 0.0 \s x -> s+x.abs.floor+x.ceil
    say: ds.fold 0.0 \s x -> s+x.exp.ln
calc xs"#,
        None,
        None,
    );
    assert!(t.grouped_steps >= 8 * 480, "{t:?}");
}

#[test]
fn a_failed_numeric_conversion_does_not_replay_a_committed_prefix() {
    let t = check(
        r#"my xs = (0..<512).map: \i -> if i == 333: 9007199254740993 else: 1
my ys = xs.map: \i -> 1.0.pow i
say: (builtin::length ys, ys[332], ys[333], ys[511])
say: ys.fold 0.0 \sum y -> sum+y"#,
        "(512, 1.0, 1.0, 1.0)\n512.0\n",
    );
    assert!(t.mapped >= 512);
}
