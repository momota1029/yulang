use super::{RunError, close, execute, roots};

#[test]
fn three_observations_use_the_exact_shapiro_angle() {
    close(
        r#"use std::stats::normality::*
my even = shapiro_wilk [-1.7e308,0,1.7e308]
my tied = shapiro_wilk [1,1,4]
my shifted = shapiro_wilk [1000000000001,1000000000002,1000000000004]
even.statistic
even.p_value
tied.statistic
tied.p_value
shifted.statistic
shifted.p_value"#,
        &[1.0, 1.0, 0.75, 0.0, 27.0 / 28.0, 0.63688684502897],
    );
}

#[test]
fn shapiro_weights_use_standardized_pairs_even_on_tiny_scales() {
    close(
        r#"use std::stats::methods::*
my x = [1.0e-200,2.0e-200,3.0e-200,4.0e-200]
my y = [1,3,4,2,5,9,5,4,2,1]
my a = x.shapiro_wilk
my b = y.shapiro_wilk
my c = y.shapiro_francia
a.statistic
a.p_value
b.statistic
b.p_value
c.statistic
c.p_value"#,
        &[
            0.992912006800619,
            0.9718770576209,
            0.8913713650482276,
            0.1757061541660061,
            0.8854758620356656,
            0.12901687561592226,
        ],
    );
}

#[test]
fn the_skew_transform_is_odd_and_vanishes_at_symmetry() {
    // Symmetry is a constraint on the transform itself. An exactly
    // zero third moment must give the same limit from either side.
    close(
        r#"use std::stats::normality::*
my a = [1,2,3,4,5,6,7,8,9,10,11,12]
my result = normal_test a
my x = [1,3,4,2,5,9,5,4,2,1]
my y = x.map (\z -> 11.0-2.0*z)
my u = normal_test x
my v = normal_test y
result.skew_z
(skew_test a).p_value
result.statistic
u.skew_z+v.skew_z
u.kurtosis_z-v.kurtosis_z
u.p_value-v.p_value"#,
        &[0.0, 1.0, 1.31072677628792, 0.0, 0.0, 0.0],
    );
}

#[test]
fn log_probabilities_survive_underflow_and_calibration_floors_are_explicit() {
    close(
        r#"use std::stats::dist::*
log_pnorm 0 1 (-50)
log_snorm 0 1 50
log_pnorm 0 1 9
log_snorm 0 1 (-9)"#,
        &[
            -1254.8313611394199,
            -1254.8313611394199,
            -1.1285884059538324e-19,
            -1.1285884059538324e-19,
        ],
    );
    assert_eq!(
        roots(
            r#"use std::stats::normality::*
my x = (1..90).fold [1.0] (\a i -> a+[0.0])
my a = anderson_normal x
my b = cvm_normal x
(a.capped,a.p_value == 3.7e-24)
(b.capped,b.p_value == 7.37e-10)
(anderson_normal [1,5,6,4,8,3,2,7]).capped"#
        ),
        ["(true, true)", "(true, true)", "false"]
    );
}

#[test]
fn normality_checks_size_and_nonzero_variation() {
    for (call, reason) in [
        ("shapiro_wilk [1,2]", "3 to 5000"),
        ("shapiro_wilk [1,1,1]", "constant"),
        ("shapiro_francia [1,2,3,4]", "5 to 5000"),
        (
            "shapiro_wilk ((0..5000).fold [] (\\a i -> a+[i]))",
            "3 to 5000",
        ),
        ("normal_test [1,2,3,4,5,6,7]", "too few"),
        ("anderson_normal [1,1,1,1,1,1,1,1]", "constant"),
        ("kurtosis_test [1,2,3,4]", "too few"),
        ("cvm_normal [1,3,2,2,1,1,9]", "too few"),
    ] {
        let source = format!("use std::stats::normality::*\n{call}");
        let r = execute(&source, &mut Vec::new());
        assert!(
            matches!(&r,Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}: {r:?}"
        );
    }
}
