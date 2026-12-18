//! Compare both machines on the very same checked and specialized program.
use super::*;

fn compile(source: &str) -> Script {
    Prelude::standard()
        .unwrap()
        .compile_script(source.into())
        .unwrap()
}

fn observe(script: &Script, depth: usize) -> (Vec<u8>, Result<Vec<String>, String>) {
    let mut text = Vec::new();
    let result = script.run(&mut text, depth).map_err(|e| format!("{e:?}"));
    (text, result)
}

fn compare(source: &str, depth: usize) -> (Vec<u8>, Result<Vec<String>, String>) {
    let mut script = compile(source);
    let words = script.words.take().expect("expected prepared scalar code");
    let baseline = (0..=depth).map(|d| observe(&script, d)).collect::<Vec<_>>();
    script.words = Some(words);
    for (d, expected) in baseline.into_iter().enumerate() {
        assert_eq!(observe(&script, d), expected, "at depth {d} in {source}");
    }
    observe(&script, depth)
}

#[test]
fn tail_chains_polymorphic_calls_and_sibling_depth() {
    let source = "my id x = x
my even n = if id (n == 0): true else: odd (id (n - 1))
my odd n = if id (n == 0): false else: even (id (n - 1))
even 19
odd 19";
    assert_eq!(compare(source, 25).1.unwrap(), ["false", "true"]);
    let siblings = "my f x = if x == 0: 1 else: f (x - 1)
my pair x = f x + f x
pair 7";
    assert_eq!(compare(siblings, 12).1.unwrap(), ["2"]);
}

#[test]
fn overflow_and_narrowing_inside_loop() {
    let source = "{
    my $sum = 9223372036854775807
    for i in 1..4:
        for j in 1..3:
            my x = $sum + i * j
            &sum = if x > 9223372036854775807: x - 1 else: x + 1
    $sum
}";
    assert_eq!(compare(source, 2).1.unwrap(), ["9223372036854775855"]);
}

#[test]
fn branch_targets_and_nonterminal_calls() {
    let source = "my f x = (if x < 0: 4 else: (if x == 0: 3 else: 5)) + 2
my g x = f (x - 1) * f x
g 0
g 1
g 2";
    assert_eq!(compare(source, 5).1.unwrap(), ["30", "35", "49"]);
}

#[test]
fn earlier_writes_survive_promotion_and_abort() {
    let source = "print \"prefix\"\nsay: 9223372036854775807 + 1\nsay: 4 / 0\nsay \"unreachable\"";
    let (out, result) = compare(source, 4);
    assert_eq!(out, b"prefix9223372036854775808\n");
    assert_eq!(result.unwrap_err(), "Abort(\"division by zero\")");
}

#[test]
fn multi_shot_continues_to_use_the_handler_machine() {
    let source = "act ask:
    our get: () -> int
catch (ask::get() + 1): ask::get(), k -> k 1 + k 2";
    let script = compile(source);
    assert!(script.words.is_none());
    assert_eq!(script.run(&mut Vec::new(), 32).unwrap(), ["5"]);
}

#[test]
fn mixed_script_keeps_closed_calls_and_output_order() {
    let source = "say [1, 2]
my even n = if n == 0: true else: odd (n - 1)
my odd n = if n == 0: false else: even (n - 1)
my fib n = if n < 2: n else: fib (n-1) + fib (n-2)
my x = fib 6
say [x, fib 5]
even x";
    let (out, roots) = compare_mixed(source, 12);
    assert_eq!(out, b"[1, 2]\n[8, 5]\n");
    assert_eq!(roots.unwrap(), ["()", "()", "true"]);
}

fn compare_mixed(source: &str, depth: usize) -> (Vec<u8>, Result<Vec<String>, String>) {
    let mut script = compile(source);
    assert!(script.words.is_none());
    let plan = script.word_calls.take().expect("closed calls");
    let baseline = (0..=depth).map(|d| observe(&script, d)).collect::<Vec<_>>();
    script.word_calls = Some(plan);
    for (d, expected) in baseline.into_iter().enumerate() {
        assert_eq!(observe(&script, d), expected, "depth {d}");
    }
    observe(&script, depth)
}

#[test]
fn mixed_calls_propagate_abort_and_large_results_without_replaying_output() {
    let source = "my add n = if n == 0: 9223372036854775807 else: add (n-1) + 1
my bad n = if n == 0: 1 / n else: bad (n-1)
say [add 1, add 2]
say (bad 3)
say 4";
    let (out, result) = compare_mixed(source, 8);
    assert_eq!(out, b"[9223372036854775808, 9223372036854775809]\n");
    assert_eq!(result.unwrap_err(), "Abort(\"division by zero\")");
}

#[test]
fn typed_recursion_keeps_the_scalar_entry_and_charges_the_first_call() {
    for suffix in ["", "\nsay [1, 2]"] {
        let mut plain = None;
        for param in ["n", "(n:int)", "(n:int):int", "n:int"] {
            let source =
                format!("my fib {param} = if n < 2: n else: fib (n-1) + fib (n-2)\nfib 4{suffix}");
            let script = compile(&source);
            let image = serde_json::to_vec(script.code.image()).unwrap();
            assert_eq!(
                plain.get_or_insert_with(|| image.clone()),
                &image,
                "{source}"
            );
            assert_eq!(script.words.is_some(), suffix.is_empty(), "{source}");
            assert_eq!(script.word_calls.is_some(), !suffix.is_empty(), "{source}");
            assert_eq!(
                observe(&script, 4),
                (vec![], Err("Timeout".into())),
                "{source}"
            );
            let (out, roots) = observe(&script, 5);
            assert_eq!(roots.unwrap()[0], "3");
            assert_eq!(
                out,
                if suffix.is_empty() {
                    b"".as_slice()
                } else {
                    b"[1, 2]\n"
                }
            );
        }
    }
}

#[test]
fn scalar_annotations_remain_constraints_across_recursive_calls() {
    let lib = Prelude::standard().unwrap();
    for source in [
        "my f (n:int) = if true: 1 else: f false\nf 0",
        "my f (n:int) = if true: 1 else: f 0\nf false",
        "my f (n:int):bool = if n == 0: 1 else: f (n-1)\nf 2",
    ] {
        let err = lib.compile_script(source.into()).err().expect("type error");
        assert_eq!(err.cause, Cause::InconsistentTypes, "{source}");
    }
    let source = "type count = int
my even (n:count):bool = if n == 0: true else: odd (n-1)
my odd(n:int):bool = if n == 0: false else: even (n-1)
odd 3";
    assert_eq!(compare(source, 5).1.unwrap(), ["true"]);
}
