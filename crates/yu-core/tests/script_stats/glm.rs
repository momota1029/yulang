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

#[test]
fn estimated_nb_size_counts_as_a_parameter_and_reuses_the_conditional_fit() {
    close(
        r#"use std::stats::methods::*
my x = [[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11]]
my y = [0,3,0,7,3,1,0,9,3,17,19,2]
my e = [1,2,1,1,3,1,2,1,2,1,2,3]
my m = x.glm_nb_exposure 60 e y
my fixed = x.negative_binomial_exposure 60 m.size e y
m.parameter_count
m.aic-fixed.aic
m.log_likelihood-fixed.log_likelihood
m.fitted_pairs.observed[3]
m.estimates.estimate[1]-fixed.coefficients[1]
(m.predict_one [4])-(fixed.predict [[4]])[0]
(m.predict_exposure [3] [[4]])[0]-m.fitted[4]
(m.glm_table 0.95).stderr[0]-m.stderr[0]
m.vcov[0][1]-fixed.vcov[0][1]
(m.mean_interval 0.95 [[1]]).upper[0]-(fixed.mean_interval 0.95 [[1]]).upper[0]"#,
        &[3., 2., 0., 7., 0., 0., 0., 0., 0., 0.],
    );
}

#[test]
fn nb_without_predictors_agrees_with_the_count_fit_including_near_poisson() {
    close(
        r#"use std::stats::methods::*
my x = [[],[],[],[],[],[],[],[]]
my y = [3,4,1,5,6,2,3,8]
my m = x.glm_nb 80 y
my c = y.fit_negative_binomial
m.size/c.parameters[0]
m.log_likelihood/c.log_likelihood
m.size_stderr
m.fitted[0]"#,
        &[1., 1., 139.28779049375754, 4.],
    );
}

#[test]
fn nb_boundary_and_failed_scoring_do_not_report_finite_estimates() {
    for (call, reason) in [
        ("glm_nb 40 [[],[],[],[]] [2,3,4,5]", "no excess variation"),
        (
            "glm_nb_offset 40 [0,1] [[],[],[]] [0,1,7]",
            "unequal column",
        ),
        ("glm_nb_exposure 40 [0,1,2] [[],[],[]] [0,1,7]", "positive"),
        ("glm_nb 1 [[0],[1],[2],[3]] [0,1,9,2]", "did not converge"),
    ] {
        let src = format!("use std::stats::glm::*\n({call}).size");
        let result = execute(&src, &mut Vec::new());
        assert!(
            matches!(&result, Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}: {result:?}"
        );
    }
}
