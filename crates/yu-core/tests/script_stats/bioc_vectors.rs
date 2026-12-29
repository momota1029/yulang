//! Independent run boundaries for numeric observations, flags and labels.
use super::{RunError, close, execute, roots};

const USE: &str = "use std::bioc::vectors::*\n";

#[test]
fn typed_runs_align_before_masking_and_coalesce_after_selection() {
    let program = r#"my labels = label_runs ["北","南","北"] [2,3,2]
my x = numeric_runs [1.5,7.0,1.5,3.0,1.5] [2,0,1,2,2]
my keep = rle_logical [true,true,false,false,false,true,true]
(x.values,x.lengths,x.ends,x.size)
(x.keep_runs keep).lengths
(labels.keep_runs keep).values
(keep.keep_runs keep).lengths
(rle [1,1,1,0,0,0,1]).keep_runs(keep).decode_runs
keep.sum_runs
labels.take_run_values [5,3,1,3]
run_id 3 x
run_id 3 labels
run_id 3 (rle [2,2,2,0])
labels.fold_run_pairs x [] (\s a b n -> s+[(a,b,n)])
labels.fold_runs [] (\s v n -> s+[(v,n)])
(x.window_runs 1 4).decode_runs
(labels.window_runs 7 0).values
labels.values"#;
    assert_eq!(
        roots(&format!("{USE}{program}")),
        [
            "([1.5, 3.0, 1.5], [3, 2, 2], [3, 5, 7], 7)",
            "[4]",
            r#"["北"]"#,
            "[4]",
            "[1, 1, 0, 1]",
            "4",
            r#"["北", "南", "北", "南"]"#,
            "1",
            "1",
            "1",
            r#"[("北", 1.5, 2), ("南", 1.5, 1), ("南", 3.0, 2), ("北", 1.5, 2)]"#,
            r#"[("北", 2), ("南", 3), ("北", 2)]"#,
            "[1.5, 1.5, 3.0, 3.0]",
            "[]",
            r#"["北", "南", "北"]"#,
        ]
    );
}

#[test]
fn integer_lengths_survive_selection_and_medians_beyond_binary64() {
    let program = r#"my n = 9007199254740993
my a = numeric_runs [0.0,1.0] [n,n-1]
my keep = logical_runs [true,false,true] [n-1,2,n-2]
my labels = label_runs ["A","B","A"] [n-1,2,n-2]
(labels.keep_runs keep).lengths
(a.keep_runs keep).lengths
(a.window_runs (n-1) 2).decode_runs
a.median_runs
a.mad_runs
keep.sum_runs
my empty = logical_runs [true] [0]
(empty.keep_runs empty).size
empty.fold_run_pairs empty [] (\s a b k -> s+[(a,b,k)])
(rle_numeric []).sum_runs"#;
    assert_eq!(
        roots(&format!("{USE}{program}")),
        [
            "[18014398509481983]",
            "[9007199254740992, 9007199254740991]",
            "[0.0, 1.0]",
            "0.0",
            "0.0",
            "18014398509481983",
            "0",
            "[]",
            "0.0",
        ]
    );
}

#[test]
fn repeated_moments_use_integer_multiplicities_and_round_after_cancellation() {
    let program = r#"my a = numeric_runs [1.0e308,1.0,-1.0e308] [2,1,2]
a.sum_runs
a.mean_runs
my b = rle_numeric [1.0,2.0,3.0,4.0]
b.variance_runs
b.sd_runs
b.median_runs
b.mad_runs"#;
    close(
        &format!("{USE}{program}"),
        &[1.0, 0.2, 5.0 / 3.0, (5.0_f64 / 3.0).sqrt(), 2.5, 1.0],
    );
}

#[test]
fn invalid_runs_and_masks_have_explicit_errors() {
    for (expr, reason) in [
        ("(logical_runs [true] [-1]).size", "negative run length"),
        ("(label_runs [\"a\"] []).size", "unequal column lengths"),
        ("(rle_numeric [1.0/0.0]).size", "expected finite values"),
        ("(rle_labels [\"a\"]).run_at 1", "index out of bounds"),
        ("(rle_numeric []).mean_runs", "empty run vector"),
        (
            "((rle_numeric [1.0]).window_runs 1 1).size",
            "invalid run window",
        ),
        (
            "((rle_numeric []).keep_runs (rle_logical [true])).size",
            "unequal run vector lengths",
        ),
    ] {
        let outcome = execute(&format!("{USE}{expr}"), &mut Vec::new());
        assert!(
            matches!(&outcome, Err(RunError::Abort(s)) if s.contains(reason)),
            "{expr}: {outcome:?}"
        );
    }
}

#[test]
fn run_folds_accept_each_nominal_column_and_wider_records() {
    let program = r#"my count s v n = s+n
fold_runs 0 count (runs [1,2] [2,1])
fold_runs 0 count (numeric_runs [2.0,1.0] [3,1])
fold_runs 0 count (logical_runs [true,false] [2,3])
fold_runs 0 count (label_runs ["a","b"] [5,1])
fold_runs [] (\s v n -> s+[(v,n)]) {values:["a","b"],lengths:[2,3],other:true}"#;
    assert_eq!(
        roots(&format!("{USE}{program}")),
        ["3", "4", "5", "6", r#"[("a", 2), ("b", 3)]"#]
    );
}

#[test]
fn paired_folds_align_named_and_structural_columns_without_requiring_lengths() {
    let program = r#"my x={values:["A","B"],ends:[2,3],size:3,extra:true}
my y=logical_runs [false,true] [1,2]
fold_run_pairs y [] (\s a b n -> s+[(a,b,n)]) x
y.fold_run_pairs x [] (\s a b n -> s+[(a,b,n)])
my z=runs [1,2] [2,1]
z.fold_run_pairs (numeric_runs [8.0,9.0] [1,2]) [] (\s a b n -> s+[(a,b,n)])"#;
    assert_eq!(
        roots(&format!("{USE}{program}")),
        [
            r#"[("A", false, 1), ("A", true, 1), ("B", true, 1)]"#,
            r#"[(false, "A", 1), (true, "A", 1), (true, "B", 1)]"#,
            "[(1, 8.0, 1), (1, 9.0, 1), (2, 9.0, 1)]"
        ]
    );
}
