use super::{RunError, close, execute, roots};

#[test]
fn a_private_predictor_can_be_calibrated_and_inspected_without_refitting() {
    close(
        r#"use std::stats::prediction::*
use std::stats::methods::*
struct plane {a:float,b:float} with:
    impl Predictor:
        pub m.predict_one x = m.a*x[0]+m.b*x[1]
my model = plane {a:2,b:3}
my x = [[1,2],[3,4],[5,6],[7,8]]
my y = [8,19,26,36]
my fit = model.split_conformal 0.8 x y
my limits = fit.conformal_interval [[1,3],[1,1]]
my curves = model.ice_curves 0 [2,5,10] x
my average = model.partial_dependence 0 [2,5,10] x
(model.predict_rows x)[1]
fit.radius
limits.lower[0]
limits.upper[1]
curves[0][2]
curves[3][1]
average[0]
average[2]
x[0][0]"#,
        &[18.0, 2.0, 9.0, 7.0, 26.0, 34.0, 19.0, 35.0, 1.0],
    );
}

#[test]
fn held_out_extremes_do_not_enter_the_scaler_or_training_response() {
    // The training rows for folds 0 and 1 have means 1 and 105 and
    // population standard deviations 1 and 5 respectively. Use the
    // transformed value itself so that leakage cannot cancel in OLS.
    close(
        r#"use std::stats::prediction::*
use std::stats::methods::*
use std::stats::features::*
my rows = [[100],[0],[110],[2]]
my ids = [0,1,0,1]
my y = [2,4,8,6]
my first x labels = predictor: \row -> row[0]
my fitted = rows.cross_fit ids (fit_regressor z_scaler first) y
my near = rows.cross_fit ids (knn_estimator 1) y
fitted[0]
fitted[1]
fitted[2]
fitted[3]
near[0]
near[3]"#,
        &[99.0, -21.0, 109.0, -20.6, 6.0, 2.0],
    );
}

#[test]
fn the_conformal_order_statistic_is_not_interpolated() {
    close(
        r#"use std::stats::prediction::*
my y = [1,2,3,4,5,6,7,8,9]
my zero = [0,0,0,0,0,0,0,0,0]
my quality = interval_report 0.8 [0,2,4,6] [1,2,3,4] [3,4,4,5]
conformal_radius 0.8 y zero
conformal_radius 0.80001 y zero
quality.coverage
quality.mean_width
quality.winkler"#,
        &[8.0, 9.0, 0.5, 1.5, 6.5],
    );
}

#[test]
fn permuting_an_unused_column_leaves_the_loss_unchanged() {
    let values = roots(
        r#"use std::stats::prediction::*
use std::stats::metrics::*
my rows = [[1.0,8.0],[2.0,7.0],[3.0,5.0],[4.0,3.0]]
my fit = predictor: \row -> row[0]
my result = permutation_importance 85 3 mse fit rows [1,2,3,4]
result.baseline
result.mean[0] > 0
result.importances[1]
rows"#,
    );
    assert_eq!(
        values,
        [
            "0.0",
            "true",
            "[0.0, 0.0, 0.0]",
            "[[1.0, 8.0], [2.0, 7.0], [3.0, 5.0], [4.0, 3.0]]"
        ]
    );
}

#[test]
fn invalid_calibration_levels_bounds_and_models_abort() {
    for (call, reason) in [
        ("conformal_radius 0.81 [1,2,3,4] [1,2,3,4]", "too few"),
        ("conformal_radius 1.0 [1] [1]", "interval level"),
        ("interval_report 0.8 [1] [3] [2]", "reversed"),
        ("interval_report 0.8 [] [] []", "empty evaluation"),
        ("partial_dependence 1 [1,2] p [[1],[2]]", "feature index"),
        (
            "permutation_importance 13 0 mse p [[1],[2]] [1,2]",
            "one permutation",
        ),
        (
            "predict_rows (predictor (\\row -> row[0]/0.0)) [[1]]",
            "nonfinite prediction",
        ),
    ] {
        let source = format!(
            "use std::stats::prediction::*\nuse std::stats::metrics::*\nmy p = predictor: \\row -> row[0]\n{call}"
        );
        let r = execute(&source, &mut Vec::new());
        assert!(
            matches!(&r,Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}: {r:?}"
        );
    }
}

#[test]
fn nearest_neighbors_supply_the_predictor_role_with_no_adapter() {
    // At x=3 the second nearest observation is the earlier of rows
    // at 2 and 4. The three absolute calibration errors are 1.5, 0.5, 2.
    close(
        r#"use std::stats::methods::*
my x = [[1],[2],[3],[4]]
my model = x.knn_regressor 2 [1,2,5,7]
my cal = model.split_conformal 0.6 [[1],[3],[4]] [0,3,8]
my bounds = cal.conformal_interval [[3.1]]
model.predict_one [3]
(model.predict_rows [[3.1]])[0]
(model.predict [[3]])[0]
cal.radius
bounds.lower[0]
bounds.upper[0]"#,
        &[3.5, 6.0, 3.5, 2.0, 4.0, 8.0],
    );
}
