use super::{RunError, close, execute, roots};

#[test]
fn a_window_view_preserves_ties_endpoints_and_custom_functions() {
    let source = r#"use std::stats::methods::*
use std::stats::*
my x = [2,5,3,2,2,6,7,2,3,1]
my w = x.window 4
w.median
w.minimum
w.maximum
w.apply span
w.quantile 0.25
(x.window 11).sd
(x.window 11).median
(x.window 1).median"#;
    assert_eq!(
        roots(source),
        [
            "[2.5, 2.5, 2.5, 4.0, 4.0, 4.5, 2.5]",
            "[2.0, 2.0, 2.0, 2.0, 2.0, 2.0, 1.0]",
            "[5.0, 5.0, 6.0, 7.0, 7.0, 7.0, 7.0]",
            "[3.0, 3.0, 4.0, 5.0, 5.0, 5.0, 6.0]",
            "[2.0, 2.0, 2.0, 2.0, 2.0, 2.75, 1.75]",
            "[]",
            "[]",
            "[2.0, 5.0, 3.0, 2.0, 2.0, 6.0, 7.0, 2.0, 3.0, 1.0]"
        ]
    );
}

#[test]
fn a_departed_outlier_does_not_pollute_the_next_window() {
    close(
        r#"use std::stats::methods::*
my small = [1e-300,2e-300,3e-300]
my big = [1e300,2e300,3e300]
my w = small.window 3
w.sd[0]
(w.pearson big)[0]
(w.covariance big)[0]
([1e300,1,2,3,4].rolling_sd 3)[1]
([1e308,1e308,-1e308,-1e308].rolling_mean 2)[0]
([1e308,1e308,-1e308,-1e308].rolling_sum 2)[1]
([1e308,-1e308].ewma 0.5)[1]
([1e16,1,-1e16].expanding_mean)[2]
([1,2,3].rolling_slope 3 [5,3,1])[0]"#,
        &[1e-300, 1.0, 1.0, 1.0, 1e308, 0.0, 0.0, 1.0 / 3.0, -2.0],
    );
}

#[test]
fn adjusted_ewm_normalizes_short_histories_and_debiases_variance() {
    close(
        r#"use std::stats::methods::*
([1,5].ewm_mean 0.5)[1]
([1,5].ewma 0.5)[1]
([1,5].ewm_variance 0.5)[0]
([1,5].ewm_covariance 0.5 [7,5])[0]
([1,5].ewm_correlation 0.5 [7,5])[0]
([1,5].expanding_variance)[0]"#,
        &[11.0 / 3.0, 3.0, 8.0, -4.0, -1.0, 8.0],
    );
}

#[test]
fn centered_trend_and_forecasts_keep_the_correct_phase_after_an_update() {
    let source = r#"use std::stats::methods::*
use std::stats::smoothing::*
struct drift {base:float, rate:float} with:
    impl Forecaster:
        pub d.forecast_at h = d.base+h*d.rate
my custom = drift {base:4,rate:1.5}
my x = [2,6,2,6,2,6]
my parts = x.decompose 2
my m = x.holt_winters 2 0.25 0.25 0.5
my updated = m.update_smoothing [2]
parts.offset
parts.pattern
parts.residuals
m.forecast 3
updated.start
updated.forecast 3
custom.forecast 4
custom.forecast 0"#;
    assert_eq!(
        roots(source),
        [
            "1",
            "[-2.0, 2.0]",
            "[0.0, 0.0, 0.0, 0.0]",
            "[2.0, 6.0, 2.0]",
            "6",
            "[6.0, 2.0, 6.0]",
            "[5.5, 7.0, 8.5, 10.0]",
            "[]"
        ]
    );
}

#[test]
fn degenerate_windows_and_invalid_seasons_fail_clearly() {
    for (call, reason) in [
        ("[1,1,2].rolling_correlation 2 [4,5,6]", "constant window"),
        ("[1,2,3].rolling_variance 1", "insufficient observations"),
        ("[2].rolling_quantile 3 1.2", "probability outside"),
        ("[1,2].ewm_variance 1.0", "alpha below one"),
        ("[2,3,1].decompose 2", "two complete periods"),
        (
            "[1,2,3,0].decompose_multiplicative 2",
            "nonpositive seasonal",
        ),
        ("([1,2].holt 0.3 0.2).forecast (-1)", "negative forecast"),
    ] {
        let r = execute(
            &format!("use std::stats::methods::*\n{call}"),
            &mut Vec::new(),
        );
        assert!(
            matches!(&r,Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}: {r:?}"
        );
    }
}
