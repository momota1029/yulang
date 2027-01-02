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

// Restore the original head, leaving all other bytecode, inputs and
// handler frames identical. A correct result alone could hide a miss.
fn compare_reductions(source: &str, plans: usize) -> (Vec<u8>, Result<Vec<String>, String>) {
    let mut script = compile(source);
    let accelerated = observe(&script, 64);
    assert_eq!(restore_reductions(&mut script), plans, "{source}");
    assert_eq!(accelerated, observe(&script, 64), "{source}");
    accelerated
}

fn restore_reductions(script: &mut Script) -> usize {
    let mut count = 0;
    for step in script.steps.get_mut() {
        if let Step::Sum(plan) = step {
            *step = Step::Eval(plan.test);
            count += 1;
        } else if let Step::Handler(op) = step
            && let crate::recursive::branch::handlers::Op::Enter(code) = op.as_mut()
            && code.collect.take().is_some()
        {
            count += 1;
        }
    }
    count
}

fn compare_sums(source: &str, plans: usize) -> (Vec<u8>, Vec<String>) {
    let (out, result) = compare_reductions(source, plans);
    (out, result.unwrap())
}

#[test]
fn column_sums_preserve_empty_singleton_and_wide_intermediate_values() {
    for (xs, seed, expected) in [
        ("[..(4..<4)]", "7", "7"),
        ("[9]", "7", "16"),
        ("[..(0..<10000)]", "0", "49995000"),
        ("[9223372036854775807,1,2,3]", "0", "9223372036854775813"),
        ("[-9223372036854775808,-1,2,3]", "0", "-9223372036854775804"),
        ("[1,2,3,4]", "9223372036854775808", "9223372036854775818"),
        (
            "[1,2]+[9223372036854775808]+[3,4]",
            "0",
            "9223372036854775818",
        ),
        (
            "[..(9223372036854775807..9223372036854775809)]",
            "0",
            "27670116110564327424",
        ),
        ("[1.0e20,1.0]+[-1.0e20,3.0,4.0]", "0.0", "7.0"),
    ] {
        let src = format!("my xs={xs}\nxs.fold {seed} (\\s x -> s+x)");
        assert_eq!(compare_sums(&src, 1).1, [expected], "{src}");
    }
}

#[test]
fn column_sums_respect_reference_reads_repeated_traversals_and_resumptions() {
    let src = "my xs=[..(1..10)]
my $n=1
for _ in 1..3:
    for x in xs:
        &n=$n+x
say $n";
    assert_eq!(compare_sums(src, 1).0, b"166\n");
    let src = r#"act choice:
    our weight: () -> int
my both (x: [_] _) = catch x:
    choice::weight(), k -> both (k 1) + both (k 2)
    n -> [n]
my xs = [..(1..10)]
both: xs.fold (choice::weight()) (\s x -> s+x)"#;
    assert_eq!(compare_sums(src, 1).1, ["[56, 57]"]);
}

#[test]
fn additional_writes_output_early_exit_and_other_operators_keep_the_loop() {
    let src = r#"my xs = [..(1..5)]
my $n = 0
for x in xs:
    if x == 4: last
    &n = $n + x
my f s x =
    say x
    &n = $n + 1
    s + x
my a = xs.fold 0 f
my b = xs.fold 20 (\s x -> s - x)
($n, a, b)"#;
    let (out, roots) = compare_sums(src, 0);
    assert_eq!(out, b"1\n2\n3\n4\n5\n");
    assert_eq!(roots.last().unwrap(), "(11, 15, 5)");
}

#[test]
fn file_import_and_loop_control_elsewhere_still_allow_pure_sums() {
    let src = r#"my skip p = std::io::file::read_text p
for _ in 0..:
    last
my xs = [..(0..<10)]
my by_fold = xs.fold 0 (\s x -> s + x)
my $by_loop = 0
for x in xs:
    &by_loop = $by_loop + x
(by_fold, $by_loop)"#;
    let (_, roots) = compare_sums(src, 2);
    assert_eq!(roots.last().unwrap(), "(45, 45)");
}

mod fill;
mod filtered;
mod rotation;
mod scale;
mod scatter;

#[test]
fn handler_hints_preserve_pattern_retry_and_shallow_resumption() {
    for (source, expected) in [
        (
            r"act ask:
    our read: int -> int
catch (ask::read 4 + 1):
    ask::read 0, k -> k 99
    ask::read n, k -> k n + k (n+1)",
            "11",
        ),
        (
            r"act ask:
    our read: int -> int
catch (catch (ask::read 4 + ask::read 5):
        ask::read 0, k -> k 99
        ask::read n, k -> k n
):
    ask::read 0, k -> k 98
    ask::read n, k -> k (n*10)",
            "54",
        ),
        (
            r"act ask:
    our read: int -> int
    our other: () -> int
catch (ask::read 4):
    ask::other(), k -> k 42
    ask::read n, k -> k (n*10)",
            "40",
        ),
    ] {
        let mut script = compile(source);
        let hinted = observe(&script, 64);
        let mut removed = 0;
        for step in script.steps.get_mut() {
            if let Step::Handler(op) = step
                && let crate::recursive::branch::handlers::Op::Perform(q) = op.as_mut()
                && q.evidence.take().is_some()
            {
                removed += 1;
            }
        }
        assert!(removed > 0, "{source}");
        assert_eq!(hinted, observe(&script, 64));
        assert_eq!(hinted, (vec![], Ok(vec![expected.to_owned()])));
    }
}
mod selection;

fn indexed_reads(script: &Script) -> usize {
    use crate::recursive::branch::lists::Op;
    script
        .steps
        .read()
        .iter()
        .filter(|step| matches!(step, Step::List(inst) if matches!(inst.op, Op::Read(..))))
        .count()
}

#[test]
fn indexed_product_evaluates_its_key_once_and_reads_only_the_selected_columns() {
    let script = compile(
        r#"struct row {position:(int,int),key:int,name:str}
my items = [row {position:(1,2),key:7,name:"a"},row {position:(3,4),key:9,name:"b"}]
my at i =
    say: i
    i
items[at 1].key
items[at 0].name"#,
    );
    let (output, values) = observe(&script, 128);
    assert_eq!(output, b"1\n0\n");
    assert_eq!(values.unwrap(), ["9", "\"a\""]);
    assert_eq!(indexed_reads(&script), 2);

    let pair = compile("my xs = [(1,(2,3)),(4,(5,6))]\nxs[1].1");
    assert_eq!(observe(&pair, 128).1.unwrap(), ["(5, 6)"]);
    assert_eq!(indexed_reads(&pair), 2);

    let updated = compile("my $xs = [(1,(2,3)),(4,(5,6))]\n&xs[0] = (7,(8,9))\n$xs[0].1");
    assert_eq!(observe(&updated, 128).1.unwrap(), ["()", "(8, 9)"]);

    let nested = compile("my xs = [(1,[2,3]),(4,[5])]\nxs[1].1[0]");
    assert_eq!(observe(&nested, 128).1.unwrap(), ["5"]);
}

#[test]
fn indexed_unit_still_checks_both_bounds() {
    for index in [-1, 2] {
        let script = compile(&format!("my xs = [(1,()),(4,())]\nxs[{index}].1"));
        assert_eq!(indexed_reads(&script), 1);
        let err = script.run(&mut Vec::new(), 128).unwrap_err();
        assert!(
            matches!(err, RunError::Abort(msg) if &*msg == format!("index {index} out of bounds for length 2"))
        );
    }
}
