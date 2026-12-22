use super::{RunError, close, execute};

const SAMPLE: &str = r#"use std::stats::methods::*
my ids = [1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5]
my z = [0,1,2,3,0,1,2,3,0,1,2,3,0,1,2,3,0,1,2,3]
my x = z.map: \v -> [v]
my y = [5,8,8,11,9,12,17,18,1,3,4,8,2,7,10,12,6,6,7,8]
"#;

#[test]
fn paired_random_effects_distinguish_known_groups_and_population_means() {
    let program = r#"my m = x.random_intercept_slope ids z y
if m.converged: 1 else: 0
if m.singular: 1 else: 0
m.parameter_count
m.coefficients[0]
m.estimates.estimate[1]
m.log_likelihood
my points = [[2],[2]]
my future = m.random_interval 0.95 [1,99] [2,2] points
future.estimate[0]-m.fitted[2]
future.estimate[1]
if future.stderr[0] < future.stderr[1]: 1 else: 0
if (m.conditional_covariance 0)[0][0] < m.random_covariance[0][0]: 1 else: 0
if m.random_covariance[1][0] > 0.4: 1 else: 0
(m.predict_random [99] [2] [[2]])[0]
m.fitted_pairs.fitted[2]-m.fitted[2]"#;
    close(
        &format!("{SAMPLE}{program}"),
        &[
            1.,
            0.,
            6.,
            4.74,
            2.24,
            -39.057847601758,
            0.,
            9.22,
            1.,
            1.,
            1.,
            9.22,
            0.,
        ],
    );
}

#[test]
fn diagonal_and_zero_covariances_are_fitted_without_inverting_the_random_covariance() {
    let program = r#"my d = x.independent_intercept_slope_ml ids z y
d.parameter_count
d.random_covariance[0][1]
if d.independent: 1 else: 0
my repeated = [2,1,1,2,2,1,1,2,2,1,1,2,2,1,1,2,2,1,1,2]
my m = x.random_intercept_slope ids z repeated
if m.converged and m.singular: 1 else: 0
m.random_covariance[0][0]
m.random_covariance[1][1]
(m.conditional_covariance 2)[0][0]
m.random[1][1]
m.fitted[0]
m.sigma*m.sigma"#;
    close(
        &format!("{SAMPLE}{program}"),
        &[5., 0., 1., 1., 0., 0., 0., 0., 1.5, 5. / 18.],
    );
}

#[test]
fn pair_models_reject_malformed_or_unidentifiable_inputs() {
    for (call, reason) in [
        ("x.random_intercept_slope ids [0,1] y", "unequal"),
        (
            "x.random_intercept_slope ids (z.map (\\v -> 1.0)) y",
            "constant random",
        ),
        (
            "x.random_intercept_slope ids (ids.map (\\i -> 1.0*i)) y",
            "variation within",
        ),
        (
            "x.random_intercept_slope (z.map (\\v -> 1)) z y",
            "three groups",
        ),
        (
            "x.random_intercept_slope [1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10] z y",
            "residual direction",
        ),
        (
            "(x.random_intercept_slope ids z y).conditional_covariance 5",
            "out of range",
        ),
    ] {
        let result = execute(&format!("{SAMPLE}{call}"), &mut Vec::new());
        assert!(
            matches!(&result,Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}: {result:?}"
        );
    }
}
