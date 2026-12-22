use super::{RunError, close, execute};

const SAMPLE: &str = r#"use std::stats::methods::*
my x = [[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11]]
my y = [2,3,7,7,12,13,11,17,18,19,20,91]
"#;

#[test]
fn downweighting_and_redescending_weights_treat_large_residuals_differently() {
    let src = r#"my a = x.huber_fit 100 y
my b = x.bisquare_fit 100 y
if a.converged and b.converged: 1 else: 0
if a.weights[11] > 0.0 and a.weights[11] < 0.05: 1 else: 0
b.weights[11]
a.estimates.estimate[1]-a.coefficients[1]
(b.predict [[5]])[0]-b.fitted[5]
a.fitted_pairs.residuals[8]-a.residuals[8]
([0,2,4].huber_weights 2)[2]
([0,1,2].bisquare_weights 2)[1]
[0,1,2].huber_loss 1 [0,0,0]
if (x.huber_fit 1 y).converged: 1 else: 0"#;
    close(
        &format!("{SAMPLE}{src}"),
        &[1., 1., 0., 0., 0., 0., 0.5, 0.5625, 2. / 3., 0.],
    );
}

#[test]
fn asymmetric_loss_and_a_dual_certificate_agree_at_the_quantile_solution() {
    let src = r#"my m = x.median_fit 60 y
my a = x.quantile_fit 60 0.2 y
my b = x.quantile_fit 60 0.9 y
m.coefficients[0]
m.coefficients[1]
a.coefficients[0]
a.coefficients[1]
b.coefficients[0]
b.coefficients[1]
if a.converged and b.converged: 1 else: 0
if m.gap < 1.0e-10 and m.feasibility < 1.0e-10: 1 else: 0
a.dual.sum
[0,2].pinball_loss 0.25 [1,0]
if (x.quantile_fit 1 0.25 y).converged: 1 else: 0"#;
    close(
        &format!("{SAMPLE}{src}"),
        &[
            2.,
            2.,
            10. / 9.,
            17. / 9.,
            2.,
            89. / 11.,
            1.,
            1.,
            0.,
            0.625,
            0.,
        ],
    );
}

#[test]
fn quantile_fits_include_exact_lines_and_constant_outcomes() {
    let src = r#"my a = x.quantile_fit 60 0.75 [1,3,5,7,9,11,13,15,17,19,21,23]
my b = x.quantile_fit 60 0.1 [5,5,5,5,5,5,5,5,5,5,5,5]
a.coefficients[1]
a.loss
b.coefficients[0]
b.loss
if a.converged and b.converged: 1 else: 0"#;
    close(&format!("{SAMPLE}{src}"), &[2., 0., 5., 0., 1.]);
}

#[test]
fn robust_estimators_reject_invalid_scales_and_controls() {
    for (call, reason) in [
        ("x.quantile_fit 60 0 y", "inside"),
        ("x.quantile_fit 60 1 y", "inside"),
        ("x.quantile_regression 50 0.0 0.5 y", "positive"),
        ("x.bisquare_regression 50 (-1.0) y", "positive"),
        ("x.huber_fit 0 y", "iterations"),
        ("x.huber_fit 60 [1,1,1,1,1,1,1,1,1,1,1,1]", "residual scale"),
    ] {
        let result = execute(&format!("{SAMPLE}{call}"), &mut Vec::new());
        assert!(
            matches!(&result,Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}: {result:?}"
        );
    }
}
