//! Compare the same checked image with and without the loop shortcut.
use super::*;

#[test]
fn constant_columns_are_real_packed_lists() {
    let source = r#"my n = builtin::length ["a","b","c","d","e"]
my $xs = (0..<n).map: \_ -> (7, 1.5, 0.0)
my old = $xs
&xs[2] = (42,3.5,1.0)
say (old[2], $xs[2], $xs[4])"#;
    let ((text, _), hits) = Step::test_fill_runs(|| compare_sums(source, 1));
    assert_eq!(hits, 1);
    assert_eq!(text, b"((7, 1.5, 0.0), (42, 3.5, 1.0), (7, 1.5, 0.0))\n");
}

#[test]
fn empty_singleton_and_nonzero_start_keep_actual_bounds() {
    for (bounds, expected, runs) in [
        ("0..<0", "[]\n", 0),
        ("0..<1", "[2]\n", 0),
        ("0..2", "[2, 2, 2]\n", 1),
        ("1..3", "[2, 2, 2]\n", 0),
        ("3..2", "[]\n", 0),
    ] {
        let source = format!("my xs = ({bounds}).map: \\_ -> 2\nsay xs");
        let ((text, result), hits) = Step::test_fill_runs(|| {
            let mut script = compile(&source);
            let fast = observe(&script, 64);
            restore_reductions(&mut script);
            assert_eq!(fast, observe(&script, 64), "{source}");
            fast
        });
        result.unwrap();
        assert_eq!(text, expected.as_bytes(), "{source}");
        assert_eq!(hits, runs, "{source}");
    }
}

#[test]
fn changing_terms_effects_and_wide_integers_run_normally() {
    for source in [
        r#"say: (0..<3).map: \i -> (i, 3.5)"#,
        r#"say: (0..<3).map: \_ -> 9223372036854775808"#,
        "my xs = (0..<3).map: \\i ->\n    say i\n    (1, 0.0)\nsay xs",
        r#"say: (0..<3).map: \i -> if i == 1: builtin::abort "stop" else: 3"#,
    ] {
        let (_, hits) = Step::test_fill_runs(|| compare_reductions(source, 0));
        assert_eq!(hits, 0, "{source}");
    }
}
