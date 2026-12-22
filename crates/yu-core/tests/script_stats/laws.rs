use super::{RunError, close, execute, roots};

#[test]
fn remote_truncation_uses_the_survival_probability() {
    close(
        r#"use std::stats::laws::*
my t = (normal 0 1).truncated 8 9
t.ppf 0.5
t.cdf 8.1
t.between 8 8.1
t.cdf 7
t.sf 8
t.pdf 10"#,
        &[
            8.084888899018166,
            0.558375401420119,
            0.558375401420119,
            0.0,
            1.0,
            0.0,
        ],
    );
}

#[test]
fn a_user_distribution_can_be_bound_shifted_and_conditioned() {
    close(
        r#"use std::stats::laws::*
struct ramp {end:float} with:
    impl ContinuousLaw:
        pub r.pdf x = if x < 0.0 or x > r.end: 0.0 else: 1.0/r.end
        pub r.cdf x = if x < 0.0: 0.0 else if x > r.end: 1.0 else: x/r.end
        pub r.sf x = if x < 0.0: 1.0 else if x > r.end: 0.0 else: 1.0-x/r.end
        pub r.ppf p = p*r.end
my base = ramp {end:1}
my law = continuous base.pdf base.cdf base.sf base.ppf
my cut = (law.location_scale 1 4).truncated 2 4
cut.pdf 3
cut.cdf 3
cut.ppf 0.25
(cut.interval 0.9).lower
(cut.interval 0.9).upper"#,
        &[0.5, 0.5, 2.5, 2.1, 3.9],
    );
}

#[test]
fn categorical_tables_preserve_zero_weights_and_the_first_reaching_index() {
    let source = r#"use std::stats::laws::*
my d = categorical [0,1,0,1,0]
d.ppf 0.5
d.ppf 0.5000000000000001
d.ppf 0.99
d.pmf 2
d.cdf 2
d.sf 2
(d.interval 0.95).lower
(d.interval 0.95).upper
my p = beta_binomial 8 1 1
p.ppf 0.5"#;
    assert_eq!(
        roots(source),
        ["1", "3", "3", "0.0", "0.5", "0.5", "1", "3", "4"]
    );
}

#[test]
fn stable_density_scaling_and_large_shapes_do_not_cancel() {
    close(
        r#"use std::stats::dist::*
dbetabinom 1 1e15 1e15 0
dbetabinom 10 1e12 2e12 3
dllogis 2 1 1e-200
dtriang 0 0 1 0
qtriang 0 0 1 1e-30
spareto 7 1 1e30
prayleigh 1 1e-95
dinvgamma 2 1 0"#,
        &[
            0.5,
            0.260122948737099,
            2e-200,
            2.0,
            5e-31,
            1e-210,
            5e-191,
            0.0,
        ],
    );
}

#[test]
fn invalid_parameters_and_empty_conditioning_events_stop() {
    for (call, reason) in [
        ("dtriang 0 3 2 1", "triangle mode"),
        ("qcat [0,0] 0.5", "positive parameter"),
        ("pcat [1,-1] 0", "negative weight"),
        ("pbetabinom (-1) 2 3 1", "negative trial count"),
        ("qbetabinom 2 0 3 0.5", "positive parameter"),
        ("((normal 0 1).truncated 1 1).cdf 1", "truncation bounds"),
        ("((uniform 0 1).truncated 2 3).cdf 2", "positive parameter"),
    ] {
        let source = format!("use std::stats::dist::*\nuse std::stats::laws::*\n{call}");
        let r = execute(&source, &mut Vec::new());
        assert!(
            matches!(&r,Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}: {r:?}"
        );
    }
}

#[test]
fn normal_quantiles_resolve_adjacent_center_probabilities_and_the_smallest_tail() {
    close(
        r#"use std::stats::dist::*
qnorm 0 1 5.0e-324
qnorm 0 1 1.0e-100
qnorm 0 1 0.25
qnorm 0 1 0.49999999999999994
qnorm 0 1 0.5000000000000001
qnorm 0 1 0.75
qnorm 0 1 0.9999999999999999
qnorm 17 5 0.5"#,
        &[
            -38.467405617144344,
            -21.273453560965322,
            -0.6744897501960817,
            -1.3914582123358836e-16,
            2.782916424671767e-16,
            0.6744897501960817,
            8.209536151601387,
            17.0,
        ],
    );
}

#[test]
fn positive_shape_functions_handle_recurrences_and_extreme_ratios() {
    // psi(2) = psi(1)+1 and trigamma(1) = pi^2/6.
    close(
        r#"use std::stats::special::*
log_gamma 1
log_beta 1 1
digamma 1
digamma 2 - digamma 1
trigamma 1
trigamma 1 - trigamma 2
log_beta 5.0e-324 2
log_beta 1.0e308 1.0e308"#,
        &[
            0.0,
            0.0,
            -0.5772156649015329,
            1.0,
            std::f64::consts::PI.powi(2) / 6.0,
            1.0,
            744.4400719213812,
            -1.3862943611198906e308,
        ],
    );
    assert_eq!(
        roots("use std::stats::special::*\ndigamma 5.0e-324"),
        ["-inf"]
    );
    for call in ["digamma 0", "trigamma (-1)", "log_gamma 0", "log_beta 2 0"] {
        let source = format!("use std::stats::special::*\n{call}");
        let r = execute(&source, &mut Vec::new());
        assert!(
            matches!(&r,Err(RunError::Abort(msg)) if msg.contains("positive")),
            "{call}: {r:?}"
        );
    }
}

#[test]
fn weibull_scales_do_not_have_to_fit_in_an_intermediate_ratio_or_exponential() {
    // Direct high-precision evaluation of k*(x/s)^k*exp(-(x/s)^k)/x.
    close(
        r#"use std::stats::dist::*
pweibull 0.001 1.0e300 1.0e-300
dweibull 0.001 1.0e300 1.0e-300
qweibull 0.001 1.0e300 0.25"#,
        &[
            0.22212438319015504,
            1.9539352072667948e296,
            8.180855222148836e-242,
        ],
    );
}
