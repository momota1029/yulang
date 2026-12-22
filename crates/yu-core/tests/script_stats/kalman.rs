use super::{RunError, close, execute};

#[test]
fn filtering_in_chunks_preserves_next_prior_and_log_likelihood() {
    close(
        r#"use std::stats::kalman::*
use std::stats::methods::*
my m = level_state 0 1 0.2 0.5
my f = m.filter_missing [[1],[1],[1]] {values:[1,99,3],present:[true,false,true]}
my first = m.filter [[1]] [1]
my second = first.continue_filter [[1],[1]] {values:[-99,3],present:[false,true]}
f.next_mean[0]-second.next_mean[0]
f.next_covariance[0][0]-second.next_covariance[0][0]
f.log_likelihood-first.log_likelihood-second.log_likelihood
f.filtered[1][0]
f.smooth.means[1][0]
f.indices[1]
f.fitted_pairs.observed[1]
(f.forecast 2)[1]-(f.forecast_interval 0.95 2).estimate[1]"#,
        &[0., 0., 0., 2. / 3., 62. / 37., 2., 3., 0.],
    );
}

#[test]
fn diffuse_priors_tiny_noise_and_unobserved_steps() {
    close(
        r#"use std::stats::kalman::*
use std::stats::methods::*
my g = [1].local_level 0 1.0e20 0 1
(g.filtered_covariance 0)[0][0]
g.smooth.signal_variance[0]
(g.forecast_interval 0.95 1).stderr[0]
my missing = {values:[100,-50],present:[false,false]}
my h = missing.kalman_missing (level_state 2 1 0.5 1) [[1],[1]]
h.log_likelihood
h.next_covariance[0][0]
h.smooth.signal[0]
my trend = [1].local_trend [0,1] [[1,0],[0,1]] 0 0 1
(trend.forecast 3)[2]"#,
        &[1., 1., std::f64::consts::SQRT_2, 0., 2., 2., 3.5],
    );
}

#[test]
fn invalid_models_and_implicit_future_designs_are_rejected() {
    for (call, reason) in [
        ("([1].local_level 0 1 0 0).summary", "positive"),
        (
            "([1].local_level 0 1 (-1) 1).summary",
            "negative square root",
        ),
        ("(m.filter [[1,0]] [1]).summary", "dimension"),
        (
            "(m.filter [[1],[2]] [1,2]).forecast 1",
            "future observation rows",
        ),
        ("(m.filter [[1]] [1]).filtered_covariance 1", "time index"),
        (
            "(m.filter_missing [[1]] {values:[1],present:[]}).summary",
            "unequal",
        ),
    ] {
        let source = format!(
            "use std::stats::kalman::*\nuse std::stats::methods::*\nmy m = level_state 0 1 0.2 0.5\n{call}"
        );
        let r = execute(&source, &mut Vec::new());
        assert!(
            matches!(&r,Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}: {r:?}"
        );
    }
}
