use super::{RunError, close, execute, roots};

#[test]
fn rectangular_products_keep_each_row_distinct_and_sum_in_column_order() {
    let values = roots(
        r#"use std::stats::matrix::*
my a = [[1,2,3],[4,5,6]]
my b = [[1,2],[0,0],[2,-1]]
matmul a b
matvec a [1,0,1]
tcrossprod a
crossprod a
matvec [[1.0e16,1.0,-1.0e16]] [1.0,1.0,1.0]
a
b"#,
    );
    assert_eq!(
        values,
        [
            "[[7.0, -1.0], [16.0, 2.0]]",
            "[4.0, 10.0]",
            "[[14.0, 32.0], [32.0, 77.0]]",
            "[[17.0, 22.0, 27.0], [22.0, 29.0, 36.0], [27.0, 36.0, 45.0]]",
            "[0.0]",
            "[[1.0, 2.0, 3.0], [4.0, 5.0, 6.0]]",
            "[[1.0, 2.0], [0.0, 0.0], [2.0, -1.0]]",
        ]
    );
}

#[test]
fn matrix_products_reject_overflow_after_a_finite_first_result() {
    for call in [
        "matmul [[1.0e308]] [[1.0,2.0]]",
        "matvec [[1.0],[1.0e308]] [2.0]",
    ] {
        let source = format!("use std::stats::matrix::*\n{call}");
        let result = execute(&source, &mut Vec::new());
        assert!(
            matches!(&result, Err(RunError::Abort(msg)) if msg.as_ref() == "stats: dot product overflow"),
            "{call}: {result:?}"
        );
    }
}

#[test]
fn the_same_factor_drives_solves_distance_and_inverse() {
    close(
        r#"use std::stats::methods::*
my a = [[4,2,2],[2,10,4],[2,4,6]]
my f = a.factor_spd
my b = [8,16,12]
my x = f.solve b
my unit = a.matmul f.inverse
x[0]
x[1]
x[2]
unit[1][1]
unit[0][2]
f.quadratic b
f.logdet
([[2,3],[3,6]].mahalanobis [0,0] [[4,0],[0,9]])[1]"#,
        &[1.0, 1.0, 1.0, 1.0, 0.0, 36.0, 144.0_f64.ln(), 6.25],
    );
}

#[test]
fn equal_risk_sets_expose_both_tie_denominators() {
    close(
        r#"use std::stats::cox::*
my rows = [[0],[0],[1],[1]]
my t = [1,2,1,2]
my e = [true,false,true,false]
my a = coxph 20 rows t e
my b = coxph_ties "breslow" 20 rows t e
a.coefficients[0]
a.stderr[0]
a.loglik
b.loglik
a.baseline.cumulative_hazard[0]
b.baseline.cumulative_hazard[0]
a.likelihood_ratio.p_value"#,
        &[
            0.0,
            2.0_f64.sqrt(),
            -12.0_f64.ln(),
            -16.0_f64.ln(),
            1.0 / 4.0 + 1.0 / 3.0,
            0.5,
            1.0,
        ],
    );
}

#[test]
fn a_new_covariate_row_reuses_the_fitted_survival_curve_role() {
    close(
        r#"use std::stats::methods::*
my rows = [[1,0],[2,1],[3,1],[5,0],[6,0],[4,1],[2,1],[1,1],[3,1],[2,0],[1,0],[3,0]]
my t = [1,2,2,3,4,5,5,6,8,9,10,12]
my flags = [true,true,true,false,true,true,false,true,false,true,true,false]
my fit = rows.coxph 30 t flags
my curve = fit.curve [3,1]
my values = curve.survival_values [0,1,4,5,7,10]
fit.coefficients[0]
fit.coefficients[1]
fit.stderr[0]
fit.stderr[1]
values[0]
values[3]
values[5]
(fit.hazard_ratio 0.95 [1,-1]).hazard_ratio"#,
        &[
            0.0644210175566,
            0.7179872613196,
            0.29389737443,
            0.882660131751,
            1.0,
            0.4815483272619,
            0.0574310989939,
            0.5201873500366156,
        ],
    );
}

#[test]
fn no_ties_agree_and_an_iteration_limit_is_observable() {
    let source = r#"use std::stats::cox::*
my x = [[1],[2],[4],[2],[3],[2],[5]]
my t = [0,1,2,3,4,5,6]
my e = [false,true,true,false,true,false,true]
my a = coxph 30 x t e
my b = coxph_ties "breslow" 30 x t e
a.coefficients
b.coefficients
a.baseline.survival
b.baseline.survival
a.baseline.cumulative_hazard[0]
a.converged
(coxph 1 x t e).converged"#;
    let result = roots(source);
    assert_eq!(result[0], result[1]);
    assert_eq!(result[2], result[3]);
    assert_eq!(&result[4..], ["0.0", "true", "false"]);
}

#[test]
fn invalid_factors_unidentifiable_models_and_unconverged_tables_stop() {
    for (call, reason) in [
        ("cholesky [[1,1],[0,1]]", "symmetric"),
        ("cholesky [[1,1],[1,1]]", "singular"),
        ("solve_spd [[4,2],[2,1]] [1,1]", "singular"),
        ("matmul [[1,2]] [[1]]", "matrix dimensions"),
        (
            "(coxph 20 [[2],[2]] [1,2] [true,false]).summary",
            "constant",
        ),
        (
            "(coxph 20 [[2],[3]] [1,2] [false,false]).summary",
            "observed event",
        ),
        (
            "(coxph_ties \"unknown\" 10 [[2],[3]] [1,2] [true,false]).summary",
            "tie method",
        ),
        (
            "(coxph 1 [[1],[2],[3],[4]] [1,2,3,4] [true,true,true,true]).table 0.95",
            "not converged",
        ),
    ] {
        let source = format!("use std::stats::matrix::*\nuse std::stats::cox::*\n{call}");
        let r = execute(&source, &mut Vec::new());
        assert!(
            matches!(&r,Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}: {r:?}"
        );
    }
}

#[test]
fn named_cox_methods_select_the_tie_denominator_without_an_option_string() {
    close(
        r#"use std::stats::methods::*
my x = [[0],[0],[1],[1]]
my t = [1,2,1,2]
my e = [true,false,true,false]
(x.coxph_efron 20 t e).loglik
(x.coxph_breslow 20 t e).loglik"#,
        &[-12.0_f64.ln(), -16.0_f64.ln()],
    );
}
