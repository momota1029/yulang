use super::close;

#[test]
fn a_weight_too_small_to_normalize_can_still_carry_the_variance() {
    close(
        r#"use std::stats::*
my w = [1.0e300,1.0e-300]
my x = [0.0,1.0e300]
weighted_mean w x
weighted_pvariance w x
weighted_mean [1.0e-300,1.0e300] [1.0e300,0.0]
weighted_pvariance [1.0e-300,1.0e300] [1.0e300,0.0]
weighted_mean [1,1] [5.0e-324,5.0e-324]
weighted_mean [1,2,1] [1.0e308,1.0,-1.0e308]"#,
        &[1.0e-300, 1.0, 1.0e-300, 1.0, f64::from_bits(1), 0.5],
    );
}
