use super::{RunError, close, execute};

#[test]
fn through_origin_fits_zeros_and_does_not_add_another_parameter() {
    close(
        r#"use std::stats::methods::*
my rows = [[1],[2],[3]]
my m = rows.lm_origin [0,3,4]
m.coefficients[0]
m.df
m.parameter_count
m.summary.uncentered_r_squared
(m.predict [[0]])[0]
(m.mean_interval 0.95 [[0]]).stderr[0]
(m.prediction_interval 0.95 [[0]]).stderr[0]
m.fitted_pairs.observed[2]
m.estimates.estimate[0]
m.vcov[0][0]"#,
        &[
            9. / 7.,
            2.,
            2.,
            162. / 175.,
            0.,
            0.,
            (13.0_f64 / 14.).sqrt(),
            4.,
            9. / 7.,
            13. / 196.,
        ],
    );
}

#[test]
fn a_manual_ones_column_recovers_the_intercept_and_the_scale_is_reversible() {
    close(
        r#"use std::stats::methods::*
my x = [[1],[2],[4],[5],[7]]
my w = [1,2,3,4,1]
my y = [2,8,6,10,13]
my a = x.weighted_lm w y
my b = [[1,1],[1,2],[1,4],[1,5],[1,7]].weighted_lm_origin w y
b.coefficients[0]-a.coefficients[0]
b.coefficients[1]-a.coefficients[1]
b.stderr[0]-a.stderr[0]
b.vcov[1][1]-a.vcov[1][1]
(b.predict [[1,2.5]])[0]-(a.predict [[2.5]])[0]
my z = [[1.0e-170],[2.0e-170],[3.0e-170]].lm_origin [0,3.0e-170,4.0e-170]
z.coefficients[0]
z.stderr[0]
z.summary.uncentered_r_squared"#,
        &[
            0.,
            0.,
            0.,
            0.,
            0.,
            9. / 7.,
            13.0_f64.sqrt() / 14.,
            162. / 175.,
        ],
    );
}

#[test]
fn through_origin_requires_full_rank_positive_weights_and_residual_df() {
    for (call, reason) in [
        ("lm_origin [[1],[2,3]] [1,2]", "ragged"),
        ("lm_origin [[1,2],[2,4],[3,6]] [1,2,3]", "rank deficient"),
        ("weighted_lm_origin [2,0] [[1],[2]] [1,2]", "positive"),
        ("lm_origin [[1]] [1]", "degrees of freedom"),
    ] {
        let src = format!("use std::stats::origin::*\n({call}).df");
        let result = execute(&src, &mut Vec::new());
        assert!(
            matches!(&result, Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}: {result:?}"
        );
    }
}
