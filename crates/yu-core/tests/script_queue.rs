#![cfg(feature = "syntax")]
//! §3b.3, §5.2–5.8. The decision to run a saved shot belongs to Yulang.
use yu_core::effect::nominal::syntax::{Diagnostic, Prelude, script::Script};

fn compile(text: &str) -> Result<Script, Diagnostic> {
    Prelude::standard().unwrap().compile_script(text.into())
}
fn run(text: &str) -> (Vec<String>, String) {
    let script = compile(text).unwrap_or_else(|e| panic!("{text}: {e:?}"));
    let mut out = Vec::new();
    let roots = script.run(&mut out, 8).unwrap();
    (roots, String::from_utf8(out).unwrap())
}

#[test]
fn three_open_ranges_yield_the_first_triple_on_both_surfaces() {
    let src = include_str!("../../../examples/06_undet_once.yu");
    assert_eq!(run(src).0, ["opt::just (3, 4, 5)"]);
    let dot = include_str!("../../../examples/playground/nondet-queue.yu");
    assert_eq!(run(dot).1, "just (3, 4, 5)\n");
}

#[test]
fn failure_resumes_the_oldest_alternative_and_success_discards_the_rest() {
    let src = "once: {my a=each [1,2]; my b=each [3,4]; say (a,b); guard (a+b > 4); (a,b)}";
    let (roots, writes) = run(src);
    assert_eq!(roots, ["opt::just (2, 3)"]);
    assert_eq!(writes, "(1, 3)\n(2, 3)\n");
    let (roots, writes) = run(&src.replace("a+b > 4", "false"));
    assert_eq!(roots, ["opt::nil"]);
    assert_eq!(writes, "(1, 3)\n(2, 3)\n(1, 4)\n(2, 4)\n");
}

#[test]
fn the_empty_queue_arm_can_be_the_only_returning_arm() {
    for src in [
        "once (nondet::reject())",
        "once: each []",
        "once: if nondet::branch(): nondet::reject() else: nondet::reject()",
    ] {
        assert_eq!(run(src).0, ["opt::nil"]);
    }
    assert_eq!(
        run("my a: opt int = once 7\ncase a: nil -> 0, just x -> x+1").0,
        ["8"]
    );
    assert!(compile("my a: opt bool = once 7\na").is_err());
}

#[test]
fn multi_shot_foreign_requests_resume_with_the_same_frontier() {
    let src = "act ask:
    our send: () -> int
my total(x: [ask] _) = catch x:
    ask::send(), k -> total(k 10)*100 + total(k 20)
    v -> case v: nil -> 0, just a -> a
total: once:
    if nondet::branch() {my x=ask::send(); guard (x > 10); x} else {2}";
    // The first reply fails and resumes 2. The second succeeds with 20.
    assert_eq!(run(src).0, ["220"]);
    let fail_both = src.replace("x > 10", "x > 30");
    assert_eq!(run(&fail_both).0, ["202"]);
}

#[test]
fn an_independent_handler_can_choose_false_first() {
    let src = "act decide:
    our fork: () -> bool
    our fail: () -> never
my first(x: [decide] _) = explore(x, []) with:
    our explore(job: [decide] _, pending) = catch job:
        decide::fork(), step -> explore(step false, pending + [step])
        decide::fail(), _ -> case pending:
            [] -> opt::nil
            [go, ..others] -> explore(go true, others)
        v -> opt::just v
first: if decide::fork() { 12 } else {say 3; decide::fail()}";
    let (roots, writes) = run(src);
    assert_eq!(roots, ["opt::just 12"]);
    assert_eq!(writes, "3\n");
    assert!(compile(&src.replace("pending + [step]", "pending + [13]")).is_err());
    assert!(compile(&src.replace("go true", "go 0")).is_err());
    assert!(compile(&src.replace("[] -> opt::nil", "[v] -> opt::nil")).is_err());
}

#[test]
fn open_range_progress_does_not_unroll_the_search() {
    let code = |n| compile(&format!("once: {{my x=each 1..; guard (x > {n}); x}}")).unwrap();
    let many = code(10000);
    assert_eq!(many.control_words(), code(1).control_words());
    assert_eq!(many.run(&mut Vec::new(), 8).unwrap(), ["opt::just 10001"]);
}

#[test]
fn discarding_a_long_unexplored_queue_needs_no_recursive_stack() {
    assert_eq!(
        run("once: {for i in 1..10000: nondet::branch(); 7}").0,
        ["opt::just 7"]
    );
}
