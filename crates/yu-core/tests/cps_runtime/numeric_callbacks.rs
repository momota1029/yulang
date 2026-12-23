//! Numeric observations of higher-order calls agree with the checked script.
use super::*;

#[test]
fn a_stored_arrow_applies_its_result_conversion_after_the_second_argument() {
    let t = check(
        r#"struct reader { f: int -> int -> float }
my flip (r: reader) = reader { f: \x y -> r.f y x }
my scale k (r: reader) = reader { f: \x y -> k * r.f x y }
my total (r: reader) =
    (0..<5).fold 0.0: \a i -> a + r.f i 3
my shift b = reader { f: \x y -> x+2*y + b }
say: total (scale 2.0 (flip (shift 2)))"#,
        "90.0\n",
    );
    assert_eq!(t.reduced, 5);
}

#[test]
fn checked_calls_can_saturate_a_function_before_or_inside_the_fold() {
    let t = check(
        r#"my run k = (0..<5).fold 0: \a i -> a+k i
my total offset f = (0..<5).fold 0: \a i -> a + f i offset
my add a b = a+b
say: run (add 3)
say: total 3 add"#,
        "25\n25\n",
    );
    assert_eq!(t.reduced, 10);
}

#[test]
fn a_strict_argument_can_compute_but_an_effectful_stage_runs_in_order() {
    let t = check(
        r#"my fold f = (0..<4).fold 0: \s i -> s+f(i+1)
my add x y = x+y
say: fold (add 6)"#,
        "34\n",
    );
    assert_eq!(t.reduced, 4);
    let t = check(
        r#"my total f = [1,2].fold 0: \a i -> a + f i {say 2; i}
my open x =
    say 1
    \y -> x+y
say: total open"#,
        "1\n2\n1\n2\n6\n",
    );
    assert_eq!(t.reduced, 0);
}

#[test]
fn a_suspended_captured_callback_can_return_twice() {
    let t = check(
        r#"act ask:
    our pick: () -> int
my calc (f: int -> [ask] int) =
    my eval x = f (x+1)
    eval 2
my inc i = i+ask::pick()
say: catch calc inc:
    ask::pick(), k -> k 2 + k 4"#,
        "12\n",
    );
    assert_eq!((t.requests, t.resumes), (1, 2));
}

#[test]
fn an_overflow_after_a_partial_call_keeps_the_completed_prefix() {
    let t = check(
        r#"my total f = [1,2,7,3].fold 0: \a i -> a + f i
my scaled scale x = scale*x
say: total (scaled 1000000000000000000)"#,
        "13000000000000000000\n",
    );
    assert_eq!(t.reduced, 2);
}

#[test]
fn the_first_abort_of_a_callback_preserves_prior_output() {
    use yu_core::effect::nominal::syntax::script::RunError;
    let source = r#"my total f = [1,2,3].fold 0: \a i -> a + f i
my g i =
    if i==2: builtin::abort "hit"
    i+1
say 4
say: total g"#;
    let (script, p) = Prelude::standard()
        .unwrap()
        .compile_cps_at(source.into(), None)
        .unwrap();
    let mut old = Vec::new();
    let mut fast = Vec::new();
    for result in [
        script.run_with_host(&mut old, 32, Host::Preview).map(drop),
        p.run_to(&mut fast, 32),
    ] {
        assert!(matches!(result, Err(RunError::Abort(msg)) if msg.as_ref() == "hit"));
    }
    assert_eq!(old, b"4\n");
    assert_eq!(fast, old);
}
