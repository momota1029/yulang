//! Explicit missing positions for finite data in rows, delayed readers and CSC.
use super::{RunError, close, execute, roots};

const IMPORTS: &str = r#"use std::bioc::missing::*
use std::bioc::delayed::*
use std::bioc::sparse::*
use std::stats::*
"#;

#[test]
fn numeric_tables_keep_present_zeros_separate_from_placeholders() {
    let src = r#"use std::stats::table::*
use std::stats::missing::*
my t = delimited "," "site,x,y\nA,0,1\nB,,2\nC,6,NA\nD,3,9\n"
my m = t.masked_table_at [1,2]
my a = numeric_columns_at [2,1] t
my b = a.masked_columns
m.row_any_missing
m.complete_row_indices
m.complete_col_indices
m.col_missing_counts
m.col_observed_means
(m.fill_masked_cols m.col_observed_means).realize
b.col_observed_medians
m.as_numeric_columns.masks
m.as_numeric_columns.columns
b.as_numeric_columns.masks
(pairwise_pearson m.as_numeric_columns).n"#;
    assert_eq!(
        roots(&format!("{IMPORTS}{src}")),
        [
            "[false, true, true, false]",
            "[0, 3]",
            "[]",
            "[1, 1]",
            "[3.0, 4.0]",
            "[[0.0, 1.0], [3.0, 2.0], [6.0, 4.0], [3.0, 9.0]]",
            "[2.0, 3.0]",
            "[[true, false, true, true], [true, true, false, true]]",
            "[[0.0, 0.0, 6.0, 3.0], [1.0, 2.0, 0.0, 9.0]]",
            "[[true, true, false, true], [true, false, true, true]]",
            "[[3, 2], [2, 3]]",
        ]
    );
}

#[test]
fn reader_skips_holes_for_statistics_filling_reordering_and_materialization() {
    let src = r#"my a = delayed 3 3: \i j ->
    if i == j: builtin::abort "read a missing position" else: i*10.0+j
my m = a.with_missing [2,0,1,2] [2,0,1,2]
m.row_any_missing
m.col_missing_counts
m.missing_at 1 1
m.missing_at 2 0
m.summarize_observed_rows sum
m.col_observed_means
m.row_observed_medians
(m.fill_masked_rows [9.0,8.0,7.0]).realize
m.as_numeric_columns.columns
my s = m.masked_subset [1,0,1] [0,1]
s.row_missing_counts
s.col_missing_counts
(s.masked_transpose.fill_masked (-1.0)).realize"#;
    assert_eq!(
        roots(&format!("{IMPORTS}{src}")),
        [
            "[true, true, true]",
            "[1, 1, 1]",
            "true",
            "false",
            "[3.0, 22.0, 41.0]",
            "[15.0, 11.0, 7.0]",
            "[1.5, 11.0, 20.5]",
            "[[9.0, 1.0, 2.0], [10.0, 8.0, 12.0], [20.0, 21.0, 7.0]]",
            "[[0.0, 10.0, 20.0], [1.0, 0.0, 21.0], [2.0, 12.0, 0.0]]",
            "[1, 1, 1]",
            "[1, 2]",
            "[[10.0, -1.0, 10.0], [-1.0, 1.0, -1.0]]",
        ]
    );
}

#[test]
fn absent_implicit_zeros_and_stored_values_both_change_divisors() {
    let src = r#"my a = [[0.0,6.0,2.0,4.0,0.0],[2.0,0.0,2.0,0.0,4.0]]
my m = (sparsify a).with_missing [0,0,0,1,1] [0,1,1,3,4]
my flags = [[false,false,true,true,true],[true,true,true,false,false]]
my d = a.with_presence flags
(m.row_observed_means)[0]
(d.row_observed_means)[0]
(m.row_observed_vars)[0]
(d.row_observed_sds)[0]
(m.row_observed_vars)[1]
(d.row_observed_sds)[1]
(m.row_observed_iqrs)[0]
(d.row_observed_mads)[0]"#;
    close(
        &format!("{IMPORTS}{src}"),
        &[
            2.0,
            2.0,
            4.0,
            2.0,
            4.0 / 3.0,
            (4.0_f64 / 3.0).sqrt(),
            2.0,
            2.9652,
        ],
    );
}

#[test]
fn observed_summaries_split_huge_zero_runs_without_visiting_every_row() {
    let src = r#"my n = 9007199254741001
my a = sparse_matrix n 3 [0,1,n-2,n-1,1,n-2,n-1] [0,0,0,0,1,1,1] [3.0,5.0,7.0,7.0,5.0,-3.0,2.0]
my m = a.with_missing [n-1,1,n-2,n-2,n-1,0,n-3] [0,0,1,1,2,2,1]
m.col_missing_counts
m.col_any_missing
m.col_observed_sums
m.col_observed_quantiles [0.0,0.5,1.0]
my s = m.masked_subset [n-1,n-2,0,n-1,1] [2,0,1,0]
s.col_missing_counts
s.row_missing_counts
(s.fill_masked (-1.0)).realize
s.col_observed_sums
s.row_observed_sums"#;
    assert_eq!(
        roots(&format!("{IMPORTS}{src}")),
        [
            "[2, 2, 2]",
            "[true, true, true]",
            "[10.0, 7.0, 0.0]",
            "[[0.0, 0.0, 7.0], [0.0, 0.0, 5.0], [0.0, 0.0, 0.0]]",
            "[3, 3, 1, 3]",
            "[3, 1, 1, 3, 2]",
            "[[-1.0, -1.0, 2.0, -1.0], [0.0, 7.0, -1.0, 7.0], [-1.0, 3.0, 0.0, 3.0], [-1.0, -1.0, 2.0, -1.0], [0.0, -1.0, 5.0, -1.0]]",
            "[0.0, 10.0, 9.0, 10.0]",
            "[2.0, 14.0, 6.0, 2.0, 5.0]",
        ]
    );
}

#[test]
fn all_missing_empty_and_complete_axes_have_distinct_summaries() {
    let src = r#"my x = [[1.0,2.0],[0.0,3.0]]
my m = x.with_presence [[false,false],[true,true]]
m.row_any_missing
m.row_observed_sums
m.summarize_observed_rows (\v -> builtin::length v)
(m.fill_masked 9.0).realize
my a = (sparse_matrix 0 3 [] [] []).with_presence []
a.complete_col_indices
a.col_observed_sums
a.as_numeric_columns.masks
my b = (sparse_matrix 3 0 [] [] []).with_missing [] []
b.row_missing_counts
b.row_any_missing
b.complete_row_indices
b.row_observed_sums
(x.with_missing [] []).complete_col_indices"#;
    assert_eq!(
        roots(&format!("{IMPORTS}{src}")),
        [
            "[true, false]",
            "[0.0, 3.0]",
            "[0, 2]",
            "[[9.0, 9.0], [0.0, 3.0]]",
            "[0, 1, 2]",
            "[0.0, 0.0, 0.0]",
            "[[], [], []]",
            "[0, 0, 0]",
            "[false, false, false]",
            "[0, 1, 2]",
            "[0.0, 0.0, 0.0]",
            "[0, 1]",
        ]
    );
}

#[test]
fn invalid_positions_replacements_and_visible_values_are_diagnosed() {
    let setup = r#"my a = delayed 2 2: \i j -> builtin::abort "unexpected read"
my x = [[1.0,0.0],[0.0,0.0]]
my m = (sparsify x).with_missing [0,0] [0,1]
"#;
    for (expr, reason) in [
        ("a.with_missing [2] [1]", "out of bounds"),
        ("a.with_missing [0,1] [1]", "unequal"),
        ("a.with_presence [[true,true]]", "presence row count"),
        (
            "a.with_presence [[true,true],[false]]",
            "presence column count",
        ),
        ("a.with_missing_pattern (sparsify [[0.0]])", "pattern shape"),
        ("m.missing_at 1 2", "out of bounds"),
        ("m.masked_subset [3] [0]", "out of bounds"),
        ("m.row_observed_means", "empty sample"),
        ("m.col_observed_vars", "insufficient"),
        ("m.fill_masked_rows [0.0]", "row count"),
        ("m.fill_masked_cols [1.0,0.0/0.0]", "finite"),
        ("m.fill_masked (0.0/0.0)", "nonfinite"),
        (
            "((delayed_rows [[1.0/0.0]]).with_missing [] []).row_observed_sums",
            "nonfinite",
        ),
        (
            "masked_columns {columns:[[1.0]],masks:[[true,false]]}",
            "column length",
        ),
        (
            "masked_table_at [0] [[\"x\"],[\"invalid\"]]",
            "invalid number",
        ),
    ] {
        let result = execute(
            &format!("{IMPORTS}{setup}my _ = {expr}\ntrue"),
            &mut Vec::new(),
        );
        assert!(
            matches!(&result, Err(RunError::Abort(s)) if s.contains(reason)),
            "{expr}: {result:?}"
        );
    }
}
