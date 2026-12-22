use super::close;

#[test]
fn narrow_densities_and_tails_remain_resolvable_at_the_peak() {
    // Reference by integration of the original densities with mpmath.
    close(
        r#"use std::stats::dist::*
my a = 1920000002021205.5
my b = 480000000505301.375
dbeta a b 0.8
pbeta a b 0.8
qbeta a b 0.5
pgamma 1000000 1 1000000
sgamma 1000000 1 1004000
qgamma 1000000 1 0.5
qinvgamma 1000000 1 1.0e-100
pgamma 1000000 1 (qgamma 1000000 1 5.0e-324)"#,
        &[
            48860251.216009855,
            0.49999999809814344,
            0.8,
            0.5001329807608725,
            0.0000323454473134777,
            999999.6666666864,
            1. / 1021424.2360360718,
            f64::from_bits(1),
        ],
    );
}

#[test]
fn gamma_retains_the_sign_of_the_product_error_near_the_binary64_limit() {
    // Both rounded products equal 1e308, but their real values straddle it.
    // Near MAX the second pair has exact product MAX, the first falls below it.
    close(
        r#"use std::stats::dist::*
my a = 1.7976931348623157e308
my x = 1.3407807929942596e154
pgamma 1.0e308 1.0e307 10.0
pgamma 1.0e308 1.0e300 1.0e8
pgamma a x x
pgamma a x 1.3407807929942597e154
dbeta 1.0e308 1.0e308 0.5
pbeta 1.0e308 1.0e308 0.5"#,
        &[
            0.,
            1.,
            0.,
            0.5,
            2. * (1e308 / std::f64::consts::PI).sqrt(),
            0.5,
        ],
    );
}

#[test]
fn concentrated_laws_resolve_alongside_default_methods_and_user_implementations() {
    close(
        r#"use std::stats::methods::*
use std::stats::bayes::*
use std::stats::dist::*
use std::stats::laws::*
struct fractions {left:float, right:float} with:
    impl ContinuousLaw:
        pub d.pdf x = dbeta d.left d.right x
        pub d.cdf x = pbeta d.left d.right x
        pub d.sf x = sbeta d.left d.right x
        pub d.ppf x = qbeta d.left d.right x
my model = fractions {left:2,right:3}
my fitted = beta_prior 1920000002021205.5 480000000505301.375
my waiting = gamma_prior 1000000 1
model.cdf 0.5
model.sf 0.5
model.ppf 0.6875
fitted.cdf 0.8
waiting.cdf 1000000
waiting.ppf 0.5
[1,2,3].mean"#,
        &[
            0.6875,
            0.3125,
            0.5,
            0.49999999809814344,
            0.5001329807608725,
            999999.6666666864,
            2.0,
        ],
    );
}
