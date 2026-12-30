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
fn adjusted_means_keep_the_scale_when_the_range_overflows() {
    assert_eq!(
        roots(
            r#"use std::stats::sliding::ewm_mean
my top = 1.7976931348623157e308
my a = ewm_mean 0.5 [top,-top,top]
my b = ewm_mean 1.0 [-0.0,5e-324,top,-top]
my c = ewm_mean 5e-324 [1,2,3]
ewm_mean 0.5 []
a[0] == top
a[1] < -5e307 and a[1] > -6e307
a[2] > 7e307 and a[2] < 8e307
b[0]
b[1] == 5e-324
b[2] == top and b[3] == -top
c"#
        ),
        [
            "[]",
            "true",
            "true",
            "true",
            "0.0",
            "true",
            "true",
            "[1.0, 1.5, 2.0]"
        ]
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
        ("[1,2].ewm_mean 0.0", "positive parameter"),
        ("[1,2].ewm_mean 1.1", "probability outside"),
        ("[1.0,1.0/0.0].ewm_mean 0.5", "expected finite values"),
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

#[test]
fn fixed_length_scans_keep_the_input_and_the_order_of_compensated_updates() {
    let src = r#"use std::stats::series::*
my xs = [3.0,-2.0,-2.0,4.0]
cumsum xs
cummin xs
cummax xs
cumprod xs
ewma 0.5 xs
rolling_sum 1 xs
rolling_sum 4 xs
rolling_sum 5 xs
rolling_mean 2 xs
xs
(cumsum [],cumprod [],cummin [],cummax [],ewma 0.5 [],rolling_sum 1 [])
(cumsum [1e20,1.0,-1e20])[2]
rolling_sum 3 [1e20,1.0,-1e20,1e20]"#;
    assert_eq!(
        roots(src),
        [
            "[3.0, 1.0, -1.0, 3.0]",
            "[3.0, -2.0, -2.0, -2.0]",
            "[3.0, 3.0, 3.0, 4.0]",
            "[3.0, -6.0, 12.0, 48.0]",
            "[3.0, 0.5, -0.75, 1.625]",
            "[3.0, -2.0, -2.0, 4.0]",
            "[3.0]",
            "[]",
            "[0.5, -2.0, 1.0]",
            "[3.0, -2.0, -2.0, 4.0]",
            "([], [], [], [], [], [])",
            "1.0",
            "[1.0, 1.0]",
        ],
    );
}
