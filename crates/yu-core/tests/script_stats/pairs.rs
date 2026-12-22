use super::{RunError, close, execute, roots};

#[test]
fn ranks_and_tie_counts_are_local_to_each_intersection() {
    close(
        r#"use std::stats::methods::*
my t = [["x","y","g"],["1","1","A"],["2","","B"],["3","3","B"],["4","2","A"],["5","5","A"]]
my cols = t.numeric_columns_at [1,0]
my r = cols.pairwise_spearman
r.n[0][0]
r.n[1][0]
r.n[1][1]
r.values[0][1]
r.values[1][0]
cols.pairwise_pearson.values[0][1]
cols.pairwise_covariance.values[0][1]
cols.pairwise_kendall.values[0][1]"#,
        &[4.0, 4.0, 5.0, 0.8, 0.8, 29.0 / 35.0, 29.0 / 12.0, 2.0 / 3.0],
    );
}

#[test]
fn an_absent_estimate_is_distinct_from_zero_and_ignores_masked_payloads() {
    assert_eq!(
        roots(
            r#"use std::stats::missing::*
my m = {columns:[[1.0,2.0,3.0],[7.0,7.0,1.0/0.0],[0.0,0.0,1.0],[0.0,0.0,0.0]],
        masks:[[true,true,true],[true,true,false],[false,false,true],[false,false,false]]}
my r = pairwise_pearson m
my s = pairwise_covariance m
r.n[1]
r.present[1]
s.present[1]
r.estimate 1 0
s.estimate 0 1
s.estimate 2 2
s.estimate 2 1
s.estimate 3 3"#
        ),
        [
            "[2, 2, 0, 0]",
            "[false, false, false, false]",
            "[true, true, false, false]",
            "opt::nil",
            "opt::just 0.0",
            "opt::nil",
            "opt::nil",
            "opt::nil",
        ]
    );
}

#[test]
fn callback_can_drop_small_cells_without_discarding_the_counts() {
    close(
        r#"use std::stats::methods::*
my t = [["a","b","c"],["1","5",""],["3","4",""],["2","","1"]]
my cols = t.numeric_columns_at [1,0,2]
my range_sum x y =
    if builtin::length x < 3: nil
    else: just: x.span + y.span
my result = cols.pairwise_statistic range_sum
result.n[1][0]
result.n[1][2]
result.values[1][1]
if result.present[1][0]: 1 else: 0
if result.present[1][1]: 1 else: 0"#,
        &[2.0, 1.0, 4.0, 0.0, 1.0],
    );
}

#[test]
fn table_and_mask_shape_errors_do_not_become_missing_cells() {
    for (expr, reason) in [
        (r#"numeric_columns_at [1,1] [["a","b"]]"#, "duplicate"),
        (r#"numeric_columns_at [1] [["a"]]"#, "out of bounds"),
        (
            r#"numeric_columns_at [0,1] [["x","y"],["","bad"]]"#,
            "invalid number",
        ),
        ("pairwise_pearson {columns:xs,masks:mask}", "no columns"),
        ("pairwise_kendall {columns:[[4]],masks:mask}", "unequal"),
        (
            "pairwise_pearson {columns:[[1,2]],masks:[[true]]}",
            "unequal",
        ),
        (
            "pairwise_covariance {columns:[[1],[2,3]],masks:[[true],[true,true]]}",
            "unequal",
        ),
        (
            "pairwise_spearman {columns:[[1.0/0.0]],masks:[[true]]}",
            "finite",
        ),
        (
            r"pairwise_statistic (\x y -> just (1.0/0.0)) {columns:[[1,2]],masks:[[true,true]]}",
            "finite",
        ),
    ] {
        let source = format!(
            "use std::stats::missing::*\nmy xs: list (list float) = []\nmy mask: list (list bool) = []\n{expr}"
        );
        let result = execute(&source, &mut Vec::new());
        assert!(
            matches!(&result, Err(RunError::Abort(message)) if message.contains(reason)),
            "{expr}: {result:?}"
        );
    }
}
