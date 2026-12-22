use super::{RunError, close, execute};

#[test]
fn exact_identification_uses_the_covariance_ratio_and_structural_residuals() {
    close(
        r#"use std::stats::methods::*
my x = [1,3,2,5,6,8,8,10]
my y = [2,6,3,6,8,12,16,12]
my z = [0,1,2,3,4,5,6,7]
my m = x.iv_simple z y
m.coefficients[1]-z.covariance(y)/z.covariance(x)
m.residuals[2]-(y[2]-m.coefficients[0]-x[2]*m.coefficients[1])
m.fitted_pairs.residuals[3]-m.residuals[3]
(m.predict [[1]])[0]-m.fitted[0]
m.estimates.stderr[1]-m.stderr[1]
m.df
m.first_df
m.hc1[1][1]-m.hc0[1][1]*8.0/6"#,
        &[0., 0., 0., 0., 0., 6., 6., 0.],
    );
}

#[test]
fn first_stage_and_overidentification_keep_the_excluded_instruments() {
    close(
        r#"use std::stats::iv::*
my x = [1,3,2,5,6,8,8,10]
my y = [2,6,3,6,8,12,16,12]
my z = [0,1,2,3,4,5,6,7]
my a = iv_simple x z y
my instruments = [[0,0],[1,0],[2,1],[3,0],[4,2],[5,1],[6,0],[7,1]]
my b = iv_fit a.controls a.endogenous instruments y
b.first_f[0]
b.partial_r_squared[0]
b.sargan.df
b.sargan.statistic
b.wu_hausman.statistic
(a.anderson_rubin [1]).statistic"#,
        &[
            47.17113239573229,
            47.17113239573229 / (47.17113239573229 + 2.5),
            1.,
            1.8019450216750768,
            0.2602970845304587,
            10.5 / (29. / 6.),
        ],
    );
}

#[test]
fn iv_rejects_underidentification_and_inapplicable_tests() {
    for (call, reason) in [
        (
            "iv_fit w [[1,2],[3,2],[4,1],[5,1]] z y",
            "fewer instruments",
        ),
        ("iv_simple [1,-1,-1,1] [0,1,2,3] y", "no first-stage"),
        ("iv_simple [1,2,2,4] [0,0,0,0] y", "constant"),
        (
            "(iv_simple [1,2,2,4] [0,1,2,3] y).sargan",
            "overidentification",
        ),
        ("anderson_rubin_test [1,2] w z z y", "incompatible matrix"),
    ] {
        let src = format!(
            "use std::stats::iv::*\nmy y = [1,2,3,5]\nmy z = [[0],[1],[2],[3]]\nmy w: list (list float) = [[],[],[],[]]\n{call}"
        );
        let r = execute(&src, &mut Vec::new());
        assert!(
            matches!(&r, Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}: {r:?}"
        );
    }
}
