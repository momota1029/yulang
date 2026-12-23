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
fn observed_discrete_medians_keep_implicit_zeros_and_skip_unreadable_positions() {
    let src = r#"use std::stats::weights::*
my a = [[0.0,9.0,0.0,12.0],[8.0,9.0,8.0,0.0]]
my d = delayed 2 4: \i j ->
    if j == 1: builtin::abort "read a hole" else: a[i][j]
my m = d.with_missing [0,1] [1,1]
my c = (sparsify a).with_missing [0,1] [1,1]
my w:array float = [1.0,6.0,3.0,4.0]
m.row_observed_weighted_medians_with tie_min w
c.row_observed_weighted_medians_with tie_max w
m.masked_transpose.col_observed_weighted_medians_with tie_mean w
c.masked_transpose.col_observed_weighted_medians_with tie_weighted w
w"#;
    assert_eq!(
        roots(&format!("{IMPORTS}{src}")),
        [
            "[0.0, 0.0]",
            "[12.0, 8.0]",
            "[6.0, 4.0]",
            "[6.0, 4.0]",
            "[1.0, 6.0, 3.0, 4.0]",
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
fn estimates_distinguish_zero_singletons_and_missing_and_skip_short_samples() {
    let src = r#"use std::stats::missing::*
my a = [[0.0,2.0,4.0],[1.0,0.0,8.0],[1.0,1.0,1.0]]
my m = (sparsify a).with_presence [[true,false,true],[false,true,false],[false,false,false]]
m.row_nobs
m.col_nobs
m.row_mean_estimates.values
m.row_mean_estimates.present
observed m.row_mean_estimates
m.row_var_estimates.present
m.row_var_estimates.values
m.row_median_estimates.present
m.row_mad_estimates.present
(m.row_estimates 2 (\v -> v[1]-v[0])).values
(m.row_estimates 0 sum).present
m.row_observed_counts 0.0
m.row_observed_tabulates [4.0,0.0,0.0]
m.row_observed_prods
m.row_observed_any 0.0
m.row_observed_all 0.0
(m.row_observed_ranks.fill_masked (-1.0)).realize
my unreadable = delayed 2 3: \i j -> builtin::abort "read an undersized column"
((unreadable.with_missing [1] [0]).col_estimates 3 mean).present"#;
    assert_eq!(
        roots(&format!("{IMPORTS}{src}")),
        [
            "[2, 1, 0]",
            "[1, 1, 1]",
            "[2.0, 0.0, 0.0]",
            "[true, true, false]",
            "[2.0, 0.0]",
            "[true, false, false]",
            "[8.0, 0.0, 0.0]",
            "[true, true, false]",
            "[true, true, false]",
            "[4.0, 0.0, 0.0]",
            "[true, true, true]",
            "[1, 1, 0]",
            "[[1, 1, 1], [0, 1, 1], [0, 0, 0]]",
            "[0.0, 0.0, 1.0]",
            "[true, true, false]",
            "[false, true, true]",
            "[[1.0, -1.0, 2.0], [-1.0, 1.0, -1.0], [-1.0, -1.0, -1.0]]",
            "[false, false, false]",
        ]
    );
}

#[test]
fn masked_ranks_skip_hidden_values_and_do_not_expand_implicit_zero_runs() {
    let src = r#"my a = sparse_matrix 1000000000 1 [0,6,7,11] [0,0,0,0] [-1.0,-9.0,3.0,3.0]
my z = a.with_missing [6,2,2] [0,0,0]
z.col_nobs
z.col_observed_tabulates [0.0,3.0,-9.0]
z.col_observed_order_stats 999999995
z.col_median_estimates.values
(z.col_estimates 999999999 mean).present
my r = z.col_observed_ranks
r.col_missing_counts
(r.fill_masked (-1.0)).block [0,1,2,6,7,11,90] [0]
my empty = (sparse_matrix 0 2 [] [] []).with_missing [] []
empty.col_mean_estimates.present
empty.col_observed_ranks.col_nobs
empty.row_observed_ranks.col_nobs
empty.col_observed_prods
my d = delayed 2 3: \i j ->
    if i == j: builtin::abort "read a hole" else: 1.0+j
my m = d.with_missing [0,1] [0,1]
(m.row_observed_ranks.fill_masked 0.0).realize
(m.col_observed_ranks.fill_masked 0.0).realize"#;
    assert_eq!(
        roots(&format!("{IMPORTS}{src}")),
        [
            "[999999998]",
            "[[999999995, 2, 0]]",
            "[0.0]",
            "[0.0]",
            "[false]",
            "[2]",
            "[[1.0], [499999999.0], [-1.0], [-1.0], [999999997.5], [999999997.5], [499999999.0]]",
            "[false, false]",
            "[0, 0]",
            "[0, 0]",
            "[1.0, 1.0]",
            "[[0.0, 1.0, 2.0], [1.0, 0.0, 2.0]]",
            "[[0.0, 1.0, 1.5], [1.0, 0.0, 1.5]]",
        ]
    );
}

#[test]
fn observed_statistics_reject_invalid_indices_thresholds_and_nonfinite_results() {
    let setup = format!("{IMPORTS}my x = [[0.0,3.0,5.0]].with_missing [0] [1]\n");
    for (call, reason) in [
        ("x.row_estimates (-1) mean", "negative minimum"),
        ("x.col_estimates 0 (\\v -> 0.0/0.0)", "nonfinite"),
        ("x.row_observed_order_stats 2", "out of bounds"),
        ("x.row_observed_order_stats (-1)", "out of bounds"),
        ("x.row_observed_counts (0.0/0.0)", "expected finite"),
        ("x.row_observed_tabulates [0.0/0.0]", "expected finite"),
    ] {
        let result = execute(&format!("{setup}{call}"), &mut Vec::new());
        assert!(
            matches!(&result, Err(RunError::Abort(s)) if s.contains(reason)),
            "{call}: {result:?}"
        );
    }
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

#[test]
fn observed_weights_follow_original_positions_past_holes_and_implicit_zeros() {
    let src = r#"my w = [1.0e308,1.0,2.0,3.0,5.0,1.0e308]
my counts = [1000,1,3,0,4,2]
my a = [[37.0,0.0,0.0,0.0,10.0,-7.0]]
my lookup i j =
    if j == 0 or j == 3 or j == 5: builtin::abort "masked measurement read"
    a[i][j]
my h = [0,0,0,0]
my k = [3,0,5,0]
my d = (delayed 1 6 lookup).with_missing h k
my m = (sparsify a).with_missing h k
my t = m.masked_transpose
(m.row_observed_weighted_means w)[0]
(d.row_observed_weighted_vars w)[0]
(t.col_observed_weighted_sds w)[0]
(m.row_observed_weighted_pvars w)[0]
(d.row_observed_weighted_psds w)[0]
(m.row_observed_weighted_medians w)[0]
(d.row_observed_weighted_mads w)[0]
(t.col_observed_frequency_medians counts)[0]
(m.row_observed_frequency_mads counts)[0]
(d.row_observed_frequency_vars counts)[0]
(t.col_observed_frequency_sds counts)[0]"#;
    close(
        &format!("{IMPORTS}{src}"),
        &[
            6.25,
            1500.0 / 34.0,
            (1500.0_f64 / 34.0).sqrt(),
            23.4375,
            23.4375_f64.sqrt(),
            40.0 / 7.0,
            5.0 * 1.4826,
            5.0,
            5.0 * 1.4826,
            200.0 / 7.0,
            (200.0_f64 / 7.0).sqrt(),
        ],
    );
}

#[test]
fn matrix_stats_permutation_excludes_holes_and_keeps_each_implicit_zero() {
    let src = r#"my w:array float = [..[1.0,2.0,3.0,4.0,5.0,6.0,7.0]]
my a = [[3.0,47.0,0.0,1.0,-4.0,0.0,-2.0]]
my d = delayed 1 7: \i j ->
    if j == 1: builtin::abort "masked measurement read"
    a[i][j]
my b = a.with_missing [0] [1]
my m = (sparsify a).with_missing [0] [1]
my t = (d.with_missing [0] [1]).masked_transpose
(b.row_observed_weighted_medians w)[0]
(b.row_observed_weighted_medians_r w)[0]
(m.row_observed_weighted_medians_r w)[0]
(t.col_observed_weighted_medians_r w)[0]
(m.row_observed_weighted_mads_r w)[0]
(t.col_observed_weighted_mads_r w)[0]
w[1]"#;
    let med = -8.0 / 13.0;
    let mad = 1.4826 * (201.0 / 143.0);
    close(
        &format!("{IMPORTS}{src}"),
        &[-0.2, med, med, med, mad, mad, 2.0],
    );
}

#[test]
fn observed_weight_support_is_checked_after_masking_and_on_empty_axes() {
    let src = r#"my a = (sparse_matrix 0 3 [] [] []).with_missing [] []
a.row_observed_weighted_means [1.0,2.0,3.0]
a.masked_transpose.col_observed_frequency_vars [1,0,1]
my b = [[1.0,6.0]].with_missing [0] [0]
b.row_observed_weighted_pvars [1.0,2.0]
b.row_observed_frequency_vars [0,2]
b.row_observed_frequency_medians [0,1]"#;
    assert_eq!(
        roots(&format!("{IMPORTS}{src}")),
        ["[]", "[]", "[0.0]", "[0.0]", "[6.0]"]
    );
    let setup = format!("{IMPORTS}my x = [[0.0,3.0,5.0]].with_missing [0] [1]\n");
    for (call, reason) in [
        ("x.row_observed_weighted_means [0,2,0]", "positive weight"),
        ("x.row_observed_weighted_vars [0,5,7]", "two positive"),
        ("x.row_observed_frequency_sds [1,2,0]", "two observations"),
        (
            "x.row_observed_frequency_medians [0,2,0]",
            "one observation",
        ),
        ("x.row_observed_weighted_mads [2,-1,1]", "negative weight"),
        ("x.row_observed_weighted_mads_r [0,2,0]", "positive weight"),
        (
            "x.row_observed_weighted_medians_r [2,-1,1]",
            "negative weight",
        ),
        ("x.row_observed_weighted_medians_r [1,2]", "weight length"),
        (
            "x.row_observed_frequency_vars [2,-1,1]",
            "negative frequency",
        ),
        ("x.row_observed_weighted_means [1,2]", "weight length"),
        ("x.col_observed_weighted_sds [1,2]", "weight length"),
        (
            "((delayed_rows [[0.0/0.0,1.0]]).with_missing [] []).row_observed_weighted_means [0,1]",
            "nonfinite",
        ),
    ] {
        let result = execute(&format!("{setup}{call}"), &mut Vec::new());
        assert!(
            matches!(&result, Err(RunError::Abort(s)) if s.contains(reason)),
            "{call}: {result:?}"
        );
    }
}
