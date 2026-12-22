use super::{RunError, close, execute, roots};

#[test]
fn grouped_binomial_agrees_with_individual_outcomes_but_counts_groups_for_bic() {
    close(
        r#"use std::stats::methods::*
my x = [[0],[1],[2],[3]]
my m = x.binomial_glm 40 [1,1,2,2] [3,3,3,3]
my rows = [[0],[0],[0],[1],[1],[1],[2],[2],[2],[3],[3],[3]]
my b = rows.logistic 40 [1,0,0,1,0,0,1,1,0,1,1,0]
m.coefficients[0]-b.coefficients[0]
m.coefficients[1]-b.coefficients[1]
m.stderr[0]-b.stderr[0]
m.stderr[1]-b.stderr[1]
m.sample_count
m.parameter_count
m.bic+2.0*m.log_likelihood
m.fitted_pairs.observed[2]
m.estimates.estimate[1]-b.coefficients[1]
(m.predict [[1.5]])[0]"#,
        &[
            0.0,
            0.0,
            0.0,
            0.0,
            4.0,
            2.0,
            4.0 * std::f64::consts::LN_2,
            2.0 / 3.0,
            0.0,
            0.5,
        ],
    );
}

#[test]
fn exposures_scale_counts_and_leave_rates_unchanged() {
    close(
        r#"use std::stats::methods::*
my x = [[],[],[],[]]
my m = x.poisson_exposure 30 [1,2,3,4] [0,2,1,2]
m.coefficients[0]
m.stderr[0]
m.fitted[2]
(m.predict [[]])[0]
(m.predict_exposure [10] [[]])[0]
(m.predict_offset [0] [[]])[0]
(m.mean_interval 0.95 [[]]).link_stderr[0]
m.vcov[0][0]
(m.quasi_table 0.95).dispersion"#,
        &[
            -std::f64::consts::LN_2,
            1.0 / 5.0_f64.sqrt(),
            1.5,
            0.5,
            5.0,
            0.5,
            1.0 / 5.0_f64.sqrt(),
            0.2,
            5.0 / 9.0,
        ],
    );
}

#[test]
fn iteration_limit_does_not_authorize_inference() {
    assert_eq!(
        roots(
            r#"use std::stats::methods::*
my x = [[0],[1],[2],[3],[4],[5]]
my y = [0,1,0,0,1,1]
(x.probit_fit 1 y).converged
(x.probit_fit 50 y).converged
(x.cloglog_fit 50 y).converged"#
        ),
        ["false", "true", "true"]
    );
    for (call, reason) in [
        ("(x.logit_fit 1 [1,0,1,1]).aic", "not converged"),
        ("(x.probit_fit 1 [1,0,1,1]).predict [[0]]", "not converged"),
        (
            "(x.cloglog_fit 1 [1,0,1,1]).glm_table 0.95",
            "not converged",
        ),
        (
            "(x.binomial_glm 20 [1,2,1,1] [2,1,3,4]).summary",
            "trial count",
        ),
        ("(x.gamma_glm 20 [1,0,1,2]).summary", "positive responses"),
        (
            "(x.negative_binomial_fit 20 0 [1,0,1,2]).summary",
            "positive",
        ),
        (
            "(x.poisson_exposure 20 [1,2,0,3] [1,0,1,2]).summary",
            "positive",
        ),
        ("(x.poisson_offset 20 [0,1] [1,0,1,2]).summary", "unequal"),
        (
            "(x.logit_fit 30 [1,0,1,1]).predict_exposure [1] [[2]]",
            "log link",
        ),
    ] {
        let src = format!("use std::stats::methods::*\nmy x = [[1],[2],[3],[4]]\n{call}");
        let r = execute(&src, &mut Vec::new());
        assert!(
            matches!(&r, Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}: {r:?}"
        );
    }
}
