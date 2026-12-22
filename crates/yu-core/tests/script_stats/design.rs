use super::{RunError, close, execute, roots};

#[test]
fn contrast_columns_are_stable_across_subsets_and_crossings() {
    let src = r#"use std::stats::design::*
use std::stats::methods::*
my z = [2,0].contrast_rows (sum_contrasts 3)
["c","a"].encode_factor ["a","b","c"] (treatment_contrasts 1 3)
[[2,3],[4,5]].interaction_block z
[[2,3],[4,5]].cross_features z
helmert_contrasts 3"#;
    assert_eq!(
        roots(src),
        [
            "[[0.0, 1.0], [1.0, 0.0]]",
            "[[-2.0, -3.0, -2.0, -3.0], [4.0, 5.0, 0.0, 0.0]]",
            "[[2.0, 3.0, -1.0, -1.0, -2.0, -3.0, -2.0, -3.0], [4.0, 5.0, 1.0, 0.0, 4.0, 5.0, 0.0, 0.0]]",
            "[[-1.0, -1.0], [1.0, -1.0], [0.0, 2.0]]"
        ]
    );
}

#[test]
fn treatment_slope_difference_and_custom_coefficient_model() {
    close(
        r#"use std::stats::design::*
use std::stats::estimates::*
use std::stats::methods::*
struct slope {b:float, se:float} with:
    impl CoefficientModel:
        pub m.coefficient_count = 1
        pub m.coefficient_value i = m.b
        pub m.coefficient_error i = m.se
my x = [[0],[1],[2],[3],[0],[1],[2],[3]]
my y = [1,2,4,4,2,4,5,9]
my g = [0,0,0,0,1,1,1,1].contrast_rows (treatment_contrasts 0 2)
my fit = (x.cross_features g).lm y
my b = fit.as_estimates
b.estimates.estimate[3]
(b.student_table 0.95 4).lower[3]-(fit.lm_table 0.95).lower[3]
(fit.as_fitted y).fitted_pairs.residuals[0]
((slope {b:1.2,se:0.3}).wald_table 0.95).statistic[0]"#,
        &[1.1, 0.0, -0.1, 4.0],
    );
}

#[test]
fn invalid_designs_and_reports_are_rejected_before_use() {
    for (call, reason) in [
        ("treatment_contrasts 2 2", "invalid reference"),
        ("sum_contrasts 1", "two levels"),
        ("[2].contrast_rows (sum_contrasts 2)", "out of bounds"),
        (
            r#"["C"].encode_factor ["A","B"] (sum_contrasts 2)"#,
            "unknown factor",
        ),
        ("[[1]].bind_features [[1],[2]]", "different numbers"),
        ("[[1.0e250]].cross_features [[1.0e250]]", "finite"),
        (
            "(regression_estimates {coefficients:[1],stderr:[-0.1]}).estimates",
            "negative standard",
        ),
        (
            "(regression_values {observed:[],fitted:[]}).fitted_pairs",
            "empty fitted",
        ),
    ] {
        let src = format!(
            "use std::stats::methods::*\nuse std::stats::design::*\nuse std::stats::estimates::*\n{call}"
        );
        let r = execute(&src, &mut Vec::new());
        assert!(
            matches!(&r, Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}: {r:?}"
        );
    }
}
