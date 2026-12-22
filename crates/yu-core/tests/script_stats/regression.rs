use super::{RunError, close, execute, roots};

#[test]
fn intercept_is_not_penalized_and_loss_scaling_is_explicit() {
    close(
        r#"use std::stats::regularized::*
my x = [[-1],[0],[1]]
my y = [-1,1,3]
my a = ridge 2.0 x y
my b = lasso (1.0/3.0) x y
my c = elastic_net (2.0/3.0) 0.5 x y
my d = elastic_net (2.0/3.0) 0.0 x y
a.coefficients[0]
a.coefficients[1]
b.coefficients[0]
b.coefficients[1]
c.coefficients[0]
c.coefficients[1]
d.coefficients[1]
lasso_alpha_max x y"#,
        &[1., 1., 1., 1.5, 1., 1., 1., 4. / 3.],
    );
}

#[test]
fn ridge_handles_repeated_and_constant_columns_with_fewer_rows_than_predictors() {
    close(
        r#"use std::stats::methods::*
my rows = [[-1,-1,5],[1,1,5]]
my fit = rows.ridge 2 [-1,3]
fit.coefficients[0]
fit.coefficients[1]
fit.coefficients[2]
fit.coefficients[3]
(fit.predict [[0,0,1]])[0]"#,
        &[1., 2. / 3., 2. / 3., 0., 1.],
    );
}

#[test]
fn descent_reports_the_iteration_limit_and_early_stationarity() {
    let source = r#"use std::stats::regularized::*
my x = [[1,2],[2,3],[5,2],[6,8]]
my y = [1,2,4,11]
my a = elastic_net_control 1 1.0e-12 0.02 0.5 x y
my b = lasso 50.0 x y
(a.converged, a.iterations)
(b.converged, b.coefficients)"#;
    assert_eq!(roots(source), ["(false, 1)", "(true, [4.5, 0.0, 0.0])"]);
}

#[test]
fn leverage_press_and_contrast_match_hand_calculations() {
    close(
        r#"use std::stats::methods::*
my x = [[1],[2],[3],[4]]
my m = x.lm [2,3,5,6]
my loo = m.leave_one_out x
my d = m.influence x
my c = m.linear_contrast 0.95 4.0 [1,2.5]
d.leverage[0]
d.leverage[1]
d.cooks_distance[0]
loo.predictions[0]
loo.press
c.estimate
c.stderr
c.p_value"#,
        &[
            0.7,
            0.3,
            7. / 18.,
            5. / 3.,
            260. / 441.,
            4.,
            0.025_f64.sqrt(),
            1.,
        ],
    );
}

#[test]
fn invalid_influence_and_penalty_inputs_have_no_silent_fallback() {
    for (call, reason) in [
        ("leave_one_out m x", "case deletion loses rank"),
        ("cluster_vcov [\"a\",\"a\",\"a\",\"a\"] m x", "two clusters"),
        ("leverage m [[1],[0],[0],[0]]", "training rows in order"),
        ("hac_vcov 4 m x", "invalid HAC lag"),
        ("robust_vcov \"bad\" m x", "unknown covariance"),
        ("ridge 0 x y", "positive parameter"),
        ("elastic_net 1.0 1.2 x y", "probability outside"),
        ("ridge_cv [] [0,1,0,1] x y", "empty penalty grid"),
    ] {
        let source = format!(
            r#"use std::stats::model::*
use std::stats::diagnostics::*
use std::stats::regularized::*
my x = [[0],[0],[0],[1]]
my y = [1,2,4,0]
my m = lm x y
{call}"#
        );
        let r = execute(&source, &mut Vec::new());
        assert!(
            matches!(&r, Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}: {r:?}"
        );
    }
}

#[test]
fn named_hc_estimators_use_the_same_leverage_for_an_intercept_only_fit() {
    close(
        r#"use std::stats::methods::*
my x = [[],[],[],[]]
my m = x.lm [1,3,5,7]
(m.hc0_vcov x)[0][0]
(m.hc1_vcov x)[0][0]
(m.hc2_vcov x)[0][0]
(m.hc3_vcov x)[0][0]
(m.hc3_table 0.95 x).stderr[0]"#,
        &[1.25, 5. / 3., 5. / 3., 20. / 9., 20.0_f64.sqrt() / 3.],
    );
}
