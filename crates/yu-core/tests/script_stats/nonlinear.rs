use super::{RunError, close, execute};

const SETUP: &str = r#"use std::stats::methods::*
my x = [[0.5],[1],[1.5],[2],[3],[5],[8],[12]]
my y = [1.9,3.2,4.4,4.7,6.1,7.3,7.9,8.8]
my f b row = b[0]*row[0]/(b[1]+row[0])
my jac b row =
    my den = b[1]+row[0]
    [row[0]/den,-b[0]*row[0]/(den*den)]
my w = [1,2,3,4,1,2,3,4]
my initial = [8.0,1.0]
"#;

#[test]
fn nonlinear_callbacks_keep_the_learned_coefficients_and_inference_coordinates() {
    let program = r#"my m = x.nls_gradient 60 initial f jac y
my q = x.nls 60 initial f y
if m.converged and q.converged: 1 else: 0
m.parameter_count
m.df
m.coefficients[0]-m.estimates.estimate[0]
m.fitted_pairs.fitted[1]-m.fitted[1]
(m.predict [[4]])[0]-f(m.coefficients,[4.0])
m.sigma*m.sigma*m.df-m.rss
m.stderr[1]*m.stderr[1]-m.vcov[1][1]
if m.coefficients[0] > 10.29 and m.coefficients[0] < 10.30: 1 else: 0
my a = m.mean_interval 0.95 [[4]]
my b = m.weighted_interval 0.95 [2] [[4]]
b.stderr[0]*b.stderr[0]-a.stderr[0]*a.stderr[0]-0.5*m.sigma*m.sigma"#;
    close(
        &format!("{SETUP}{program}"),
        &[1., 3., 6., 0., 0., 0., 0., 0., 1., 0.],
    );
}

#[test]
fn an_exact_model_can_finish_at_its_start_but_a_spent_budget_is_flagged() {
    let program = r#"my exact = x.map: f initial
my m = x.nls 10 initial f exact
m.rss
m.iterations
if m.converged: 1 else: 0
if (x.nls 1 initial f y).converged: 1 else: 0
my line b row = b[0]+b[1]*row[0]
my known = x.weighted_lm w y
my fit = x.weighted_nls 50 w [0,0] line y
if fit.converged: 1 else: 0
if (fit.coefficients[1]-known.coefficients[1])*(fit.coefficients[1]-known.coefficients[1]) < 1.0e-14: 1 else: 0"#;
    close(&format!("{SETUP}{program}"), &[0., 0., 1., 0., 1., 1.]);
}

#[test]
fn check_model_and_gradient_shapes_weights_and_rank() {
    for (call, reason) in [
        ("(x.nls 0 initial f y).summary", "iterations"),
        ("(x.nls 50 [] f y).summary", "dimensions"),
        (
            "(x.nls_gradient 50 initial f (\\b r -> [1.0]) y).summary",
            "unequal",
        ),
        (
            "(x.weighted_nls 50 [0,1,1,1,1,1,1,1] initial f y).summary",
            "positive",
        ),
        (
            "(x.nls 50 initial (\\b r -> b[0]*r[0]) y).summary",
            "rank deficient",
        ),
        ("(x.nls 50 initial f y).predict [[1,2]]", "predictor count"),
        (
            "(x.nls 1 initial f y).mean_interval 0.9 x",
            "did not converge",
        ),
    ] {
        let result = execute(&format!("{SETUP}{call}"), &mut Vec::new());
        assert!(
            matches!(&result,Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}: {result:?}"
        );
    }
}
