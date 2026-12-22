use super::{RunError, close, execute};

#[test]
fn conjugate_intercept_matches_the_univariate_update() {
    close(
        r#"use std::stats::bayes::*
use std::stats::bayes_lm::*
my prior = linear_prior [2] [[0.25]] 3 1
my xs = [1,5,2,3,2]
my a = (normal_inverse_gamma 2 4 3 1).update xs
my b = prior.update [[],[],[],[],[]] xs
a.center-b.coefficients[0]
a.scale-b.scale
a.shape-b.shape
(a.mean_law.ppf 0.05)-((b.coefficient_law 0).ppf 0.05)
(a.predictive.ppf 0.975)-((b.predictive []).ppf 0.975)
(b.update [] []).summary.n"#,
        &[0., 0., 0., 0., 0., 5.],
    );
}

#[test]
fn redundant_columns_are_regularized_and_predictions_include_new_noise() {
    close(
        r#"use std::stats::methods::*
my fit = [[-1,-1],[1,1]].bayes_lm 2 1 1 [-1,1]
fit.coefficients[0]
fit.coefficients[1]
fit.coefficients[2]
fit.scale
my m = fit.mean_interval 0.9 [[0,0]]
my p = fit.predict_interval 0.9 [[0,0]]
p.scale[0]*p.scale[0]-m.scale[0]*m.scale[0]
my a = fit.posterior_predict 371 2 [[1,1]]
my b = fit.posterior_predict a.seed 1 [[1,1]]
my c = fit.posterior_predict 371 3 [[1,1]]
b.predictions[0][0]-c.predictions[2][0]"#,
        &[0., 1. / 3., 1. / 3., 4. / 3., 2. / 3., 0.],
    );
}

#[test]
fn bayesian_regression_checks_priors_design_and_posterior_moments() {
    for (call, reason) in [
        ("linear_prior [1] [[0]] 2 1", "positive definite"),
        ("linear_prior [1] [[1]] 0 1", "positive parameter"),
        ("bayes_lm 0 1 2 [[1]] [1]", "positive parameter"),
        ("p.update [[1,2]] [1]", "number of predictors"),
        ("p.update [[1]] []", "unequal column"),
        ("(p.coefficient_law 2).pdf 0", "index out of bounds"),
        ("(p.update [[1]] [3]).vcov", "variance does not exist"),
        ("p.posterior_predict 34 3 p.rows", "prediction points"),
    ] {
        let src = format!(
            "use std::stats::bayes_lm::*\nmy p = linear_prior [0,0] [[1,0],[0,1]] 0.5 1\n{call}"
        );
        let r = execute(&src, &mut Vec::new());
        assert!(
            matches!(&r, Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}: {r:?}"
        );
    }
}
