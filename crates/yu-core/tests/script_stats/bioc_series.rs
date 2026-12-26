//! Per-axis operations on synthetic finite measurements, including huge implicit runs.
use super::{RunError, close, execute, roots};

const IMPORTS: &str = r#"use std::bioc::*
use std::bioc::delayed::*
use std::bioc::sparse::*
use std::bioc::series::*
"#;

#[test]
fn scans_and_differences_preserve_matrix_orientation() {
    let src = r#"my x = [[2.0,0.0,-1.0],[3.0,-1.0,4.0]]
my a = assay_array x
my s = sparsify_array a
my d = delayed_rows x
x.row_cumsums
s.col_cumsums
a.row_cumprods
d.col_cumprods
s.row_cummaxs
x.col_cummins
d.row_cummins
a.col_cummaxs
s.row_diffs 1
a.col_diffs 1
(s.sparse_row_diffs 1).realize
(s.sparse_col_diffs 1).realize
x.row_diffs 3
d.col_diffs 4"#;
    assert_eq!(
        roots(&format!("{IMPORTS}{src}")),
        [
            "[[2.0, 2.0, 1.0], [3.0, 2.0, 6.0]]",
            "[[2.0, 0.0, -1.0], [5.0, -1.0, 3.0]]",
            "[[2.0, 0.0, -0.0], [3.0, -3.0, -12.0]]",
            "[[2.0, 0.0, -1.0], [6.0, -0.0, -4.0]]",
            "[[2.0, 2.0, 2.0], [3.0, 3.0, 4.0]]",
            "[[2.0, 0.0, -1.0], [2.0, -1.0, -1.0]]",
            "[[2.0, 0.0, -1.0], [3.0, -1.0, -1.0]]",
            "[[2.0, 0.0, -1.0], [3.0, 0.0, 4.0]]",
            "[[-2.0, -1.0], [-4.0, 5.0]]",
            "[[1.0, -1.0, 5.0]]",
            "[[-2.0, -1.0], [-4.0, 5.0]]",
            "[[1.0, -1.0, 5.0]]",
            "[[], []]",
            "[]",
        ]
    );
}

#[test]
fn lag_two_is_distinct_from_two_successive_differences() {
    let setup = r#"my x = [[-4.0,1.0,2.0,4.0,7.0,9.0,10.0]]
my d = delayed_rows x
my m = (sparsify x).sparse_transpose
"#;
    assert_eq!(
        roots(&format!("{IMPORTS}{setup}x.row_diffs 2")),
        ["[[6.0, 3.0, 5.0, 5.0, 3.0]]"]
    );
    // Adjacent second differences are [-4,1,1,-1,-1]. Their sample variance is 4.2.
    let src = r#"(x.row_var_diffs 2)[0]
(d.row_sd_diffs 2)[0]
(m.col_var_diffs 2)[0]
(m.col_sd_diffs 2)[0]
(x.row_iqr_diffs 2)[0]
(d.row_mad_diffs 2)[0]
(m.col_mad_diffs 2)[0]
(m.col_iqr_diffs 2)[0]
(x.row_iqr_diffs 0)[0]"#;
    let sd = 1.05_f64.sqrt();
    close(
        &format!("{IMPORTS}{setup}{src}"),
        &[1.05, sd, 1.05, sd, 1.0, 1.4826, 1.4826, 1.0, 6.5],
    );
}

#[test]
fn products_and_scaled_differences_survive_intermediate_overflow_and_underflow() {
    let src = r#"my x = [[0.0,1.1e154,0.0],[1.0e308,-1.0e308,0.0],[0.0,5e-324,0.0]]
my m = (sparsify x).sparse_transpose
(x.row_var_diffs 1)[0]
(m.col_var_diffs 1)[0]
(x.row_sd_diffs 1)[1]
(m.col_sd_diffs 1)[1]
(x.row_sd_diffs 1)[2]
(m.col_sd_diffs 1)[2]
my a = [[1e308,1e308,1e-308,1e-308],[1e-300,1e-300,1e300,-1e300],[1e308,1e308,0.0,2.0]]
(a.row_prods)[0]
((sparsify a).row_prods)[1]
(a.row_prods)[2]
((sparsify a).row_prods)[2]"#;
    let tiny = f64::from_bits(1);
    close(
        &format!("{IMPORTS}{src}"),
        &[
            1.21e308, 1.21e308, 1.5e308, 1.5e308, tiny, tiny, 1.0, -1.0, 0.0, 0.0,
        ],
    );
}

#[test]
fn delayed_group_means_read_only_requested_positions_and_keep_multiplicity() {
    let src = r#"my d = delayed 2 4: \i j ->
    if j == 1 or j == 3: i*10.0+j else: builtin::abort "unexpected cell"
d.row_set_means [[3,1],[3,3,3,1],[1]]
d.delayed_transpose.col_set_means [[3,1],[3,3,3,1],[1]]
d.row_set_means []
d.col_set_means []
my a = [[-1.0,0.0,3.0],[3.0,0.0,3.0]]
my m = sparsify a
m.col_tabulates [0.0,3.0,-1.0,3.0,7.0]
a.row_tabulates [3.0,0.0,-1.0]
m.row_tabulates []
m.row_counts 0.0
m.row_counts 3.0
m.row_all 3.0
m.col_any 3.0"#;
    assert_eq!(
        roots(&format!("{IMPORTS}{src}")),
        [
            "[[2.0, 2.5, 1.0], [12.0, 12.5, 11.0]]",
            "[[2.0, 12.0], [2.5, 12.5], [1.0, 11.0]]",
            "[[], []]",
            "[]",
            "[[0, 1, 1, 1, 0], [2, 0, 0, 0, 0], [0, 2, 0, 2, 0]]",
            "[[1, 1, 1], [2, 1, 0]]",
            "[[], []]",
            "[1, 1]",
            "[1, 2]",
            "[false, false]",
            "[true, false, true]",
        ]
    );
}

#[test]
fn compressed_differences_preserve_exact_dimensions_and_skip_cancellations() {
    let src = r#"my n = 9007199254740995
my m = sparse_matrix n 3 [0,1,n-2,n-1,1,n-2,n-1] [0,0,0,0,1,1,1] [3.0,5.0,7.0,7.0,5.0,-3.0,2.0]
my a = m.sparse_col_diffs 1
my b = m.sparse_row_diffs 1
(a.rows,a.cols,a.col_ptr,a.row_index,a.values)
(b.rows,b.cols,b.col_ptr,b.row_index,b.values)
m.col_tabulates [0.0,5.0,7.0,5.0]
m.col_counts 0.0
m.col_prods
m.col_mad_diffs 1
m.col_iqr_diffs 2
m.col_set_means [[1,n-1],[n-2]]"#;
    assert_eq!(
        roots(&format!("{IMPORTS}{src}")),
        [
            "(9007199254740994, 3, [0, 3, 7, 7], [0, 1, 9007199254740992, 0, 1, 9007199254740992, 9007199254740993], [2.0, -5.0, 7.0, 5.0, -5.0, -3.0, 5.0])",
            "(9007199254740995, 2, [0, 3, 6], [0, 9007199254740993, 9007199254740994, 1, 9007199254740993, 9007199254740994], [-3.0, -10.0, -5.0, -5.0, 3.0, -2.0])",
            "[[9007199254740991, 1, 2, 1], [9007199254740992, 1, 0, 1], [9007199254740995, 0, 0, 0]]",
            "[9007199254740991, 9007199254740992, 9007199254740995]",
            "[0.0, 0.0, 0.0]",
            "[0.0, 0.0, 0.0]",
            "[0.0, 0.0, 0.0]",
            "[[6.0, 3.5, 0.0], [7.0, -3.0, 0.0]]",
        ]
    );
}

#[test]
fn set_totals_preserve_repeated_positions_and_compensate_cancellation() {
    let src = r#"my x = [[1.0e24,3.0,-1.0e24],[1.0,2.0,3.0]]
x.row_set_sums [[0,1,2],[1,1],[2,0]]
my d = delayed 3 2: \i j ->
    if i == 1: builtin::abort "unused row" else: 10.0*i+j
d.col_set_sums [[2,0],[0,0]]"#;
    assert_eq!(
        roots(&format!("{IMPORTS}{src}")),
        [
            "[[3.0, 6.0, 0.0], [6.0, 4.0, 4.0]]",
            "[[20.0, 22.0], [0.0, 2.0]]"
        ]
    );
}

#[test]
fn empty_dimensions_preserve_independent_axis_length() {
    let src = r#"my a = sparse_matrix 0 2 [] [] []
my b = sparse_matrix 3 0 [] [] []
a.col_prods
b.row_prods
a.col_tabulates [0.0,1.0]
b.row_tabulates [0.0,1.0]
a.col_all 0.0
b.row_any 0.0
b.row_all 1.0
a.row_cumsums
b.col_cumsums
(a.sparse_col_diffs 2).col_ptr
(b.sparse_row_diffs 1).col_ptr"#;
    assert_eq!(
        roots(&format!("{IMPORTS}{src}")),
        [
            "[1.0, 1.0]",
            "[1.0, 1.0, 1.0]",
            "[[0, 0], [0, 0]]",
            "[[0, 0], [0, 0], [0, 0]]",
            "[true, true]",
            "[false, false, false]",
            "[true, true, true]",
            "[]",
            "[[], [], []]",
            "[0, 0, 0]",
            "[0]",
        ]
    );
}

#[test]
fn reject_invalid_lags_orders_and_selections_before_reading() {
    let setup = r#"my x = [[1.0,2.0],[2.0,1.0]]
my d = delayed 2 2: \i j -> builtin::abort "unexpected cell"
my m = sparsify x
"#;
    for (expr, reason) in [
        ("d.row_diffs 0", "nonpositive lag"),
        ("m.sparse_col_diffs (-1)", "nonpositive lag"),
        ("x.row_mad_diffs (-1)", "negative difference order"),
        ("d.col_iqr_diffs 2", "no remaining"),
        ("m.row_var_diffs 1", "insufficient"),
        ("d.row_set_means [[0],[2]]", "out of bounds"),
        ("d.col_set_means [[0],[]]", "empty index group"),
        ("d.row_set_sums [[0],[2]]", "out of bounds"),
        ("d.col_set_sums [[0],[]]", "empty index group"),
        (
            "(delayed_rows [[0.0/0.0]]).row_set_means [[0]]",
            "nonfinite",
        ),
        ("m.row_tabulates [0.0/0.0]", "expected finite values"),
        ("m.row_counts (0.0/0.0)", "nonfinite comparison"),
        ("m.col_counts (1.0/0.0)", "nonfinite comparison"),
        (
            "(sparsify [[1e308,-1e308]]).sparse_row_diffs 1",
            "nonfinite difference",
        ),
    ] {
        let result = execute(&format!("{IMPORTS}{setup}{expr}"), &mut Vec::new());
        assert!(
            matches!(&result, Err(RunError::Abort(s)) if s.contains(reason)),
            "{expr}: {result:?}"
        );
    }
}
