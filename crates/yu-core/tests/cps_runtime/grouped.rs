//! Reference and register machines agree on the complete output of each traversal.
use super::*;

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
}
