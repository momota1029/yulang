use super::{RunError, close, execute};

#[test]
fn adf_compares_a_common_range_then_refits_with_a_shorter_lag() {
    close(
        r#"use std::stats::methods::*
my xs = [0,4,3,5,4,8,10,1,1,1,0,3,1,4,3,8,2,4,7,9,2,1]
my fit = xs.adf_trend_bic 4
fit.comparison_n
fit.lag
fit.n
fit.statistic-(xs.adf_trend 0).statistic
fit.criteria[0]
(xs.adf_test 2).statistic
(xs.adf_test 2).p_value
(xs.adf_no_constant 0).statistic
(xs.adf_quadratic 1).critical[1]
my shifted = xs.map: \x -> 1000000000000.0+4.0*x
(shifted.adf_test 2).statistic-(xs.adf_test 2).statistic
(shifted.kpss_test 2).statistic-(xs.kpss_test 2).statistic"#,
        &[
            17.,
            0.,
            21.,
            0.,
            95.01649156056956,
            -2.556794862904462,
            0.10225965404663645,
            -1.8076379953566324,
            -4.1736855,
            0.,
            0.,
        ],
    );
}

#[test]
fn bartlett_windows_include_both_edges_and_kpss_bounds_are_explicit() {
    close(
        r#"use std::stats::methods::*
my x = [-1,1,-1,1]
x.long_run_variance 0
x.long_run_variance 1
x.long_run_variance 3
my stable = x.kpss_test 0
stable.statistic
stable.p_lower
stable.p_upper
my drift = [1,2,3,4,5,6,7,8,9,10].kpss_test 0
drift.p_lower
drift.p_upper
my y = [0,4,3,5,4,8,10,1,1,1,0,3,1,4,3,8,2,4,7,9,2,1]
y.kpss_auto.lag
y.kpss_trend_auto.lag"#,
        &[1., 0.25, 0.25, 0.125, 0.1, 1., 0., 0.01, 1., 1.],
    );
}

#[test]
fn stationarity_rejects_constant_exact_trend_and_invalid_lags() {
    for (call, reason) in [
        ("adf_test 0 [1,1,1,1,1]", "constant ADF"),
        ("adf_aic 2 [1,1,2,3,4]", "invalid ADF"),
        ("adf_trend (-1) [1,4,2,3,4]", "invalid ADF"),
        ("kpss_auto [0,0,0]", "constant KPSS"),
        ("kpss_trend 1 [1,2,3,4]", "deterministic trend"),
        ("kpss_test 3 [3,2,1]", "long-run variance lag"),
        ("long_run_variance (-1) [1,1]", "long-run variance lag"),
    ] {
        let src = format!("use std::stats::stationarity::*\n{call}");
        let result = execute(&src, &mut Vec::new());
        assert!(
            matches!(&result, Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}: {result:?}"
        );
    }
}
