//! Numeric observations of higher-order calls agree with the checked script.
use super::*;

#[test]
fn mapped_words_keep_their_prefix_on_big_integer_fallback() {
    let t = check(
        r#"my scale k = [1,2,5,3].map: \x -> x*k
say: scale 2000000000000000000"#,
        "[2000000000000000000, 4000000000000000000, 10000000000000000000, 6000000000000000000]\n",
    );
    assert_eq!(t.mapped, 2);
}

#[test]
fn a_repeated_map_can_leave_at_the_first_overflow() {
    let t = check(
        r#"my translate x = if x==24: 9223372036854775807 else: 3*x
my apply f =
    my xs = (0..<48).map: \i -> 1+f i
    say (xs[0], xs[23], xs[24], xs[25], xs[47])
apply translate"#,
        "(1, 70, 9223372036854775808, 76, 142)\n",
    );
    assert_eq!(t.mapped, 24);
    assert!(t.repeated_steps > 0);
}

#[test]
fn a_real_map_only_appends_single_results_from_the_numeric_window() {
    let t = check(
        r#"my one (x:float) = x*x + 1.0
my two (x:float) = (x, x+1.0)
say: [2.0,3.0].map one
say: [2.0,3.0].map two"#,
        "[5.0, 10.0]\n[(2.0, 3.0), (3.0, 4.0)]\n",
    );
    assert_eq!(t.mapped, 2);
    assert_eq!(t.real_plans, 4);
}

#[test]
fn mapping_rechecks_captures_at_each_traversal() {
    let t = check(
        r#"my apply f =
    my ys = (0..<48).map: \i -> f (i+1)
    say (ys[0], ys[17], ys[47])
my offset k = \x -> x+k
my scale k x = x*k
apply (offset 1)
apply (scale 3)
apply (offset 8)"#,
        "(2, 19, 49)\n(3, 54, 144)\n(9, 26, 56)\n",
    );
    assert_eq!(t.mapped, 144);
    assert!(t.repeated_steps > 96);
}

#[test]
fn a_callback_can_suspend_after_a_checked_map_prefix() {
    let t = check(
        r#"act bit:
    our coin: () -> bool
my both(action: [bit] _) = catch action:
    bit::coin(), k -> both(k true) + both(k false)
my choose x = if bit::coin(): x else: 10
my apply (f:int -> [bit] int) = [1,2,3].map: \x -> if x==2: f x else: x
say: both: apply choose"#,
        "[1, 2, 3, 1, 10, 3]\n",
    );
    assert_eq!((t.mapped, t.requests, t.resumes), (1, 1, 2));
}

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
fn a_prepared_call_rechecks_its_target_and_reads_the_current_captures() {
    let t = check(
        r#"struct reader { f: int -> int -> float }
my total (r:reader) bias =
    (0..<32).fold 0.0: \s i -> s+r.f i bias
my offset n = reader { f: \a b -> a+b+n }
my mul n = reader { f: \a b -> a*b-n }
say: total (offset 1) 3
say: total (offset 3) 2
say: total (mul 2) 4
say: total (offset 5) 1"#,
        "624.0\n656.0\n1920.0\n688.0\n",
    );
    assert_eq!(t.reduced, 128);
    assert!(t.callback_plans > 0);
    assert!(t.repeated_steps > 0);
    // Even two successive calls of the same closure body can have
    // distinct environments. Each fold must start with a fresh check.
    assert_eq!(t.callback_plans - t.repeated_steps, 4);
}

#[test]
fn a_closed_step_may_combine_an_integer_cursor_with_real_arguments() {
    let t = check(
        r#"my f x y = if x < y: x+1.0 else: x-1.0
my total n = (0..<n).fold 0.0: \s i -> f s 100.0
say: total 201
say: total 200"#,
        "99.0\n100.0\n",
    );
    assert_eq!(t.reduced, 401);
    assert!(t.repeated_steps > 350);
}

#[test]
fn two_alternating_callbacks_can_reuse_the_same_fold_entry() {
    // No single target can cover more than 96 elements.
    let t = check(
        r#"my apply f = (0..<48).fold 0: \s i -> s+f i
my inc i = i+1
my double i = i*2
say: apply inc
say: apply double
say: apply inc
say: apply double"#,
        "1176\n2256\n1176\n2256\n",
    );
    assert!(t.callback_plans > 96);
}

#[test]
fn a_prefix_built_by_the_caller_reloads_each_saved_argument() {
    let t = check(
        r#"my total f = (0..<64).fold 0: \s i -> s+f i
my plus n x = x+n
my times n x = x*n
say: total (plus 3)
say: total (times 7)
say: total (plus 5)"#,
        "2208\n14112\n2336\n",
    );
    assert_eq!(t.reduced, 192);
    assert!(t.callback_plans > 128);
}

#[test]
fn a_callback_can_alternate_between_one_and_three_saved_arguments() {
    let t = check(
        r#"my total f = (0..<40).fold 0: \s i -> s + f i
my eval a b c x = a*b+c-x
my plus a b = a+b
say: total (eval 3 4 5)
say: total (plus 7)
say: total (eval 7 3 8)"#,
        "-100\n1060\n380\n",
    );
    assert!(t.callback_plans > 80);
}

#[test]
fn a_recursive_replacement_still_charges_depth_after_warmup() {
    use yu_core::effect::nominal::syntax::script::RunError;
    let source = r#"my total f = (0..<32).fold 0: \s i -> s+f i
my inc i = i+1
my down i = if i==0: 0 else: down (i-1)
say: total inc
say: total down"#;
    let (script, p) = Prelude::standard()
        .unwrap()
        .compile_cps_at(source.into(), None)
        .unwrap();
    let mut old = Vec::new();
    let mut fast = Vec::new();
    assert!(matches!(
        script.run_with_host(&mut old, 8, Host::Preview),
        Err(RunError::Timeout)
    ));
    assert!(matches!(p.run_to(&mut fast, 8), Err(RunError::Timeout)));
    assert_eq!(old, b"528\n");
    assert_eq!(fast, old);
    let (full, t) = p.observe(64).unwrap();
    assert_eq!(full, b"528\n0\n");
    assert!(t.callback_plans > 0);
}

#[test]
fn an_effectful_replacement_uses_the_original_calling_convention() {
    let t = check(
        r#"my total f = (0..<32).fold 0: \s i -> s + f i
my plain i = i+1
my display i =
    if i==30: say 42
    i
say: total plain
say: total display
say: total plain"#,
        "528\n42\n496\n528\n",
    );
    assert_eq!(t.reduced, 64);
    assert!(t.callback_plans > 32);
}

#[test]
fn prepared_branches_and_failed_arithmetic_use_the_current_element() {
    let t = check(
        r#"my total f = (0..<40).fold 0: \a i -> a + f i
my scale n = \x -> if x < n: 2*x else: x-n
say: total (scale 30)
say: total (scale 10)"#,
        "915\n525\n",
    );
    assert!(t.callback_plans > 0);
    let t = check(
        r#"my sum f = (0..<24).fold 0: \a i -> a + f i
my run(x:int) = if x == 20: 9223372036854775807 else: 1
say: sum run"#,
        "9223372036854775830\n",
    );
    assert!(t.callback_plans > 0);
    assert_eq!(t.reduced, 20);
}

#[test]
fn the_first_abort_of_a_callback_preserves_prior_output() {
    use yu_core::effect::nominal::syntax::script::RunError;
    let source = r#"my total f = (0..<42).fold 0: \a i -> a + f i
my g i =
    if i==24: builtin::abort "hit"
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
