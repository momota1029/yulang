use super::{RunError, close, execute, roots};

#[test]
fn random_walk_and_twice_integrated_predictions_restore_the_level() {
    close(
        r#"use std::stats::methods::*
my r = [0,1,0,1,0,1].arima_fit 0 1 0
my f = r.forecast_interval 0.95 4
f.estimate[3]
f.stderr[3]
r.sigma
my y = [0,1,3,4,6,9]
my d = y.arima_fit 0 2 0
(d.forecast 3)[2]
(d.forecast_interval 0.9 3).stderr[2]
d.fitted_pairs.residuals[1]
d.sample_count
my drift = [0,1,4,5,8].arima_css 50 0 1 0 true
drift.location
(drift.forecast 3)[2]"#,
        &[1., 2., 1., 18., 14.0_f64.sqrt(), -1., 4., 2., 14.],
    );
}

#[test]
fn stable_invertible_recurrences_and_conditional_least_squares() {
    assert_eq!(
        roots(
            r#"use std::stats::methods::*
[0.6,-0.2].ar_stationary
[1].ar_stationary
[0.9,0.4].ar_stationary
[0.9,0.4].ma_invertible
[-1].ma_invertible
[0.5].arma_impulse [0.25] 4
[1,0,0,0].arma_response [0.5] [0.25]
([1,2,5,1,4,3,4,2].arima_css 1 1 0 0 true).converged"#
        ),
        [
            "true",
            "false",
            "false",
            "true",
            "false",
            "[1.0, 0.75, 0.375, 0.1875]",
            "[1.0, 0.75, 0.375, 0.1875]",
            "false"
        ]
    );
    close(
        r#"use std::stats::methods::*
my xs = [3,4,6,5,8,2,5,7,6,4,3]
my m = xs.arima_fit 2 0 0
my b = xs.ar_fit 2
m.ar[1]-b.coefficients[2]
(m.forecast 4)[3]-(b.forecast_ar 4)[3]"#,
        &[0., 0.],
    );
}

#[test]
fn invalid_orders_and_unfinished_models_do_not_forecast() {
    for (call, reason) in [
        ("(x.arima_fit 0 3 0).summary", "orders"),
        ("(x.arima_fit 4 0 1).summary", "history"),
        ("(x.select_arima 4 0 2).orders", "AICc"),
        ("(x.arima_css 1 1 0 0 true).forecast 4", "not converged"),
        ("(x.arima_fit 0 1 0).forecast (-1)", "negative forecast"),
        ("simulate_arma 1 5 0 [1] [] 0 1", "nonstationary"),
    ] {
        let src = format!(
            "use std::stats::arima::*\nuse std::stats::methods::*\nmy x = [1,2,5,1,4,3,4,2]\n{call}"
        );
        let r = execute(&src, &mut Vec::new());
        assert!(
            matches!(&r, Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}: {r:?}"
        );
    }
}
