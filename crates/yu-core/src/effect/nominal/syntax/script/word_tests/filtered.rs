use super::*;

const EXAMPLE: &str = include_str!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../examples/17_filtered_columns.yu"
));

#[test]
fn both_filtered_traversals_are_recognized_including_with_loop_control() {
    for prefix in ["", "for _ in 0..:\n    last\n"] {
        let (out, _) = compare_sums(&format!("{prefix}{EXAMPLE}"), 2);
        assert_eq!(out, b"(3, 46, 11)\n(3, 46, 11)\n");
    }
    let measured = compile(include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../tools/script-time/filtered.yu"
    )));
    assert_eq!(
        measured
            .steps
            .read()
            .iter()
            .filter(|s| matches!(s, Step::Sum(_)))
            .count(),
        2
    );
}

#[test]
fn filtered_column_sum_preserves_order_bounds_and_rejected_suffix() {
    for (xs, seed, test, expected) in [
        ("[..(4..<4)]", "7", "x > 0", "7"),
        ("[7]", "7", "x == 7", "14"),
        ("[..(0..<20)]", "7", "x < 0", "7"),
        ("[..(0..<20)]", "7", "x < 3", "10"),
        ("[0,1,2,3,1]", "0", "x == 1", "2"),
        (
            "[9223372036854775807,1,2,3]",
            "0",
            "x > 0",
            "9223372036854775813",
        ),
        (
            "[-9223372036854775808,-1,2,3]",
            "0",
            "x < 0",
            "-9223372036854775809",
        ),
        (
            "[..(0..<3)]",
            "9223372036854775808",
            "x > 0",
            "9223372036854775811",
        ),
        (
            "[1,2]+[9223372036854775808]+[3,4]",
            "0",
            "x > 1",
            "9223372036854775817",
        ),
        ("[1.0e20,1.0,-1.0e20,3.0,4.0]", "0.0", "x < 2.0e20", "7.0"),
    ] {
        let source = format!("my xs = {xs}\nxs.fold {seed} (\\s x -> if {test}: s+x else: s)");
        assert_eq!(compare_sums(&source, 1).1, [expected], "{source}");
    }
}

#[test]
fn a_short_column_fails_at_the_original_read_even_on_a_rejected_row() {
    let src = EXAMPLE.replace("[4, 1, 5, 3, 2, 0]", "[4, 1, 5]");
    let (out, result) = compare_reductions(&src, 2);
    assert!(out.is_empty());
    assert!(result.unwrap_err().contains("Abort"));
}

#[test]
fn filtered_tuple_rows_use_the_same_guard_for_int_and_float() {
    let src = r#"my rows = [(1, 2.0), (3, 4.0), (5, 6.0), (1, 8.0)]
my add (n, sx, sy) (x, y) =
    if x > 1: (n + 1, sx + x, sy + y)
    else: (n, sx, sy)
rows.fold (2, 0, 0.0) add"#;
    assert_eq!(compare_sums(src, 1).1, ["(4, 8, 10.0)"]);
}

#[test]
fn repeated_scans_resumptions_and_nonzero_lower_bounds() {
    let src = r#"my xs = [..(0..<7)]
my $s = 1
for k in 1..3:
    for x in xs:
        if x < k: &s = $s + x
for i in 2..<7:
    my x = xs[i]
    if x < 4: &s = $s + x
say $s"#;
    assert_eq!(compare_sums(src, 2).0, b"10\n");
    let src = r#"act choice:
    our weight: () -> int
my both (x: [_] _) = catch x:
    choice::weight(), k -> both (k 1) + both (k 2)
    n -> [n]
my xs = [..(0..<6)]
both: xs.fold (choice::weight()) (\s x -> if x < 4: s+x else: s)"#;
    assert_eq!(compare_sums(src, 1).1, ["[7, 8]"]);
}

#[test]
fn dependent_updates_effects_and_early_exit_keep_the_original_loop() {
    let src = r#"my xs = [..(0..<6)]
my $n = 0
my $sx = 0
for x in xs:
    if x > 2:
        &n = $n + 1
        &sx = $sx + $n
for x in xs:
    if x > 2:
        &sx = $sx + x
        &sx = $sx + 1
for x in xs:
    if x > 2:
        say x
        &n = $n + 1
        last
my f (a,b) x = if x < 2: (a+x, b+1) else: (b,a)
($n, $sx, xs.fold (0,0) f)"#;
    let (out, roots) = compare_sums(src, 0);
    assert_eq!(out, b"3\n");
    assert_eq!(roots.last().unwrap(), "(4, 21, (1, 2))");
}

#[test]
fn a_wide_tuple_can_still_batch_selections_on_fallback() {
    for xs in ["[..(0..<8)]", "[0,1,2]+[3,4,5,6,7]"] {
        let source = format!(
            "my xs = {xs}
my add (n, total, a, b) x =
    if x < 3: (n+1, total+x, a+1, b+x)
    else: (n, total, a, b)
xs.fold (0, 2, 4, 6) add"
        );
        assert_eq!(compare_sums(&source, 1).1, ["(3, 5, 7, 9)"]);
    }
}

#[test]
fn row_expressions_share_arithmetic_across_loops_and_folds() {
    let src = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/18_row_expressions.yu"
    ));
    assert_eq!(compare_sums(src, 2).0, b"(3, 170, 429)\n(3, 170, 429)\n");
    let src = "my xs=[..(0..<7)]
my ys=[..(7..<14)]
my f s i =
    my x=xs[i]
    my y=ys[i]
    s+x*y
say ((0..<7).fold 0 f)
my $s=0
for i in 0..<7:
    my x=xs[i]
    my y=ys[i]
    &s=$s+x*y
say $s";
    assert_eq!(compare_sums(src, 2).0, b"238\n238\n");
}

#[test]
fn intermediate_overflow_and_float_order_in_row_expressions() {
    for (xs, seed, term, result) in [
        ("[9223372036854775807,3,4,5]", "7", "(x+1)-x", "11"),
        ("[-9223372036854775808,0,1]", "0", "(x-1)-x", "-3"),
        ("[4294967296,1,2,3]", "0", "x*x", "18446744073709551630"),
        ("[1.0e20,1.0,-1.0e20,3.0]", "0.0", "(x+1.0)-x", "2.0"),
        ("[..(0..<10)]", "0", "(x-2)*(x+3)", "270"),
    ] {
        let src = format!("my xs = {xs}\nxs.fold {seed} (\\s x -> s + ({term}))");
        assert_eq!(compare_sums(&src, 1).1, [result], "{src}");
    }
}

#[test]
fn row_expression_does_not_cache_the_handler_or_replay_a_request() {
    let src = r#"act choice:
    our weight: () -> int
my both (x: [_] _) = catch x:
    choice::weight(), k -> both (k 1) + both (k 2)
    n -> [n]
my xs = [..(0..<4)]
both: xs.fold (choice::weight()) (\s x -> s+x*x)"#;
    assert_eq!(compare_sums(src, 1).1, ["[15, 16]"]);
    let src = r#"my xs = [..(0..<4)]
my show x =
    say x
    x * x
xs.fold 0 (\s x -> s + show x)"#;
    assert_eq!(compare_sums(src, 0).0, b"0\n1\n2\n3\n");
}

#[test]
fn numeric_map_preserves_the_seed_views_and_late_overflow() {
    for (xs, term, result) in [
        ("[..(0..<6)]", "x*x+3", "[3, 4, 7, 12, 19, 28]"),
        (
            "[1,2,4294967296,4]",
            "x*x",
            "[1, 4, 18446744073709551616, 16]",
        ),
        ("[..(0..<0)]", "x+1", "[]"),
        ("[1]", "x+1", "[2]"),
        ("[1.0,2.0,3.0]", "x*x", "[1.0, 4.0, 9.0]"),
        ("[1,2]+[3,4]", "x*x", "[1, 4, 9, 16]"),
    ] {
        let src = format!("my xs={xs}\nxs.map (\\x -> {term})");
        assert_eq!(compare_sums(&src, 1).1, [result], "{src}");
    }
}

#[test]
fn finite_nondeterminism_keeps_order_multiplicity_and_rejection() {
    for (xs, guard, term, expected) in [
        ("[4,7,2,7,6]", "x > 4", "x*x", "[49, 49, 36]"),
        ("[..(0..<10)]", "x < 3", "x", "[0, 1, 2]"),
        ("[..(0..<10)]", "x == 42", "x+1", "[]"),
        ("[..(0..<0)]", "x == 42", "x+1", "[]"),
        ("[4,7]+[7,6]", "x > 4", "x*x", "[49, 49, 36]"),
        (
            "[4294967296,2,3]",
            "x > 0",
            "x*x",
            "[18446744073709551616, 4, 9]",
        ),
    ] {
        let src = format!(
            "use std::control::nondet::*
my xs={xs}
nondet::list:
    my x = each xs
    guard ({guard})
    {term}"
        );
        assert_eq!(compare_sums(&src, 1).1, [expected], "{src}");
    }
}

#[test]
fn nested_choices_once_and_effectful_search_stay_on_handlers() {
    let src = r#"use std::control::nondet::*
my xs=[1,2]
my replies = nondet::list:
    my x=each xs
    my y=each [3,4]
    guard (x+y > 4)
    (x,y)
my first = once:
    my x=each xs
    my y=each [3,4]
    guard (x+y > 4)
    (x,y)
my noisy = nondet::list:
    my x=each xs
    guard (x > 0)
    say x
    x*x
say replies
say first
say noisy"#;
    let (out, _) = compare_sums(src, 0);
    assert_eq!(
        String::from_utf8(out).unwrap(),
        "1\n2\n[(1, 4), (2, 3), (2, 4)]\njust (2, 3)\n[1, 4]\n"
    );
}

#[cfg(all(feature = "jit", target_pointer_width = "64"))]
#[test]
fn large_maps_report_native_execution_or_retry_after_late_overflow() {
    for (term, success) in [("x*x+3", 1), ("x*200000000000000", 0)] {
        let src = format!(
            "my xs = [..(0..<66000)]\nmy ys = xs.map (\\x -> {term})\nys.fold 0 (\\s x -> s+x)"
        );
        let (result, runs) = Step::test_map_backend(true, || compare_sums(&src, 2));
        assert_eq!(runs, success);
        assert_eq!(result.1.len(), 1);
    }
}

#[cfg(all(feature = "jit", target_pointer_width = "64"))]
#[test]
#[ignore = "release performance comparison, see tools/script-time/README.md"]
fn compare_row_backends() {
    let mut script = compile(
        "my xs = [..(0..<1000000)]\nmy ys = xs.map (\\x -> x*x+3)\nys.fold 0 (\\s x -> s+x)",
    );
    let fast = script.steps.read().to_vec();
    let mut ordinary = fast.clone();
    let mut restored = 0;
    for step in &mut ordinary {
        if let Step::Sum(plan) = step {
            *step = Step::Eval(plan.test);
            restored += 1;
        }
    }
    assert_eq!(restored, 2);
    let n = 1_000_000i64;
    let expected = (n * (n - 1) * (2 * n - 1) / 6 + 3 * n).to_string();
    for (sample, order) in [[0, 1, 2], [2, 1, 0], [1, 0, 2], [0, 2, 1]]
        .iter()
        .enumerate()
    {
        for &backend in order {
            script
                .steps
                .get_mut()
                .clone_from_slice(if backend == 0 { &ordinary } else { &fast });
            let ((output, elapsed), runs) = Step::test_map_backend(backend == 2, || {
                let start = std::time::Instant::now();
                let result = observe(&script, 64);
                (result, start.elapsed())
            });
            assert_eq!(runs, usize::from(backend == 2));
            assert_eq!(output, (vec![], Ok(vec![expected.clone()])));
            println!(
                "sample={sample} backend={backend} ns={}",
                elapsed.as_nanos()
            );
        }
    }
}
