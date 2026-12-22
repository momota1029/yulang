use super::{RunError, close, execute};

#[test]
fn covariance_divisors_and_scalar_target_preserve_the_trace() {
    close(
        r#"use std::stats::methods::*
my x = [[1,1],[3,5],[5,9]]
my s = x.empirical_covariance
my a = s.shrunk_covariance 0.25
my unit = s.shrunk_covariance 1
s[0][0]
s[1][0]
x.covariance_matrix[1][0]
a[0][0]
a[1][0]
a[0][0]+a[1][1]
unit[1][1]
unit[0][1]"#,
        &[
            8.0 / 3.0,
            16.0 / 3.0,
            8.0,
            11.0 / 3.0,
            4.0,
            40.0 / 3.0,
            20.0 / 3.0,
            0.0,
        ],
    );
}

#[test]
fn shrinkage_handles_constant_data_and_more_features_than_rows() {
    close(
        r#"use std::stats::methods::*
my flat = [[1,4],[1,4],[1,4]]
my wide = [[1,2,3,4],[0,2,1,4],[2,4,3,2]]
my high = wide.oas
my low = wide.ledoit_wolf
my a = high.covariance.matmul high.covariance.inverse_spd
my b = low.covariance.matmul low.covariance.inverse_spd
flat.ledoit_wolf.shrinkage
flat.oas.shrinkage
a[3][3]
a[0][2]
b[2][2]
b[1][0]"#,
        &[0.0, 1.0, 1.0, 0.0, 1.0, 0.0],
    );
}

#[test]
fn one_column_hotelling_recovers_the_two_sided_t_tests() {
    close(
        r#"use std::stats::methods::*
my x = [[1],[3],[2],[5],[7],[0]]
my y = [[1],[3],[2],[3],[5],[1]]
my a = x.hotelling_test [1]
my b = x.paired_hotelling y
my c = x.two_sample_hotelling y
my xs = [1,3,2,5,7,0]
my ys = [1,3,2,3,5,1]
my t = xs.t_test 1
a.t_squared-t.statistic*t.statistic
a.p_value-t.p_value
b.p_value-(xs.paired_t ys).p_value
c.p_value-(xs.pooled_t ys).p_value
(a.hotelling_region 0.95).lower[0]-(t.t_interval 0.95).lower"#,
        &[0.0, 0.0, 0.0, 0.0, 0.0],
    );
}

#[test]
fn the_ellipsoid_uses_one_critical_value_for_all_directions() {
    close(
        r#"use std::stats::methods::*
my x = [[1,2],[3,3],[2,6],[5,4],[7,8],[0,4]]
my h = x.hotelling_test [1,3]
my a = h.hotelling_contrast 0.95 [1,0]
my b = h.hotelling_contrast 0.95 [1,-1]
my region = h.hotelling_region 0.95
h.t_squared
h.statistic
h.p_value
a.lower-region.lower[0]
a.upper-region.upper[0]
b.estimate
b.lower
b.upper"#,
        &[
            75.0 / 19.0,
            30.0 / 19.0,
            0.3122837370242215,
            0.0,
            0.0,
            -1.5,
            -5.02729648674664,
            2.02729648674664,
        ],
    );
}

#[test]
fn malformed_covariances_and_unestimable_mean_vectors_abort() {
    for (call, reason) in [
        ("cov_to_cor [[1,0],[0,0]]", "positive"),
        ("cov_to_cor [[1,1],[0,1]]", "asymmetric"),
        ("shrunk_covariance 1.1 [[1]]", "outside"),
        ("hotelling_test [1,2] [[1,2],[3,4]]", "too few"),
        ("hotelling_test [1,2] [[1,2],[3,4],[4,5]]", "singular"),
        ("paired_hotelling [[1],[2],[3]] [[1],[2]]", "unequal"),
    ] {
        let src = format!("use std::stats::covariance::*\n{call}");
        let r = execute(&src, &mut Vec::new());
        assert!(
            matches!(&r,Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}: {r:?}"
        );
    }
}
