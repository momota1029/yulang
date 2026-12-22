use super::{RunError, close, execute, roots};

#[test]
fn plot_points_and_both_sides_of_a_jump_use_a_user_law() {
    close(
        r#"use std::stats::laws::*
use std::stats::methods::*
struct interval {width:float} with:
    impl ContinuousLaw:
        pub d.pdf x = 1.0/d.width
        pub d.cdf x = x/d.width
        pub d.sf x = 1.0-x/d.width
        pub d.ppf p = p*d.width
my d = interval {width:2}
my x = [1.5,0.5]
my qq = x.qq_plot d
my pp = x.pp_plot d
my fit = x.cdf_distances d
my result = x.ks_one_sample d
qq.theoretical[0]
qq.sample[1]
pp.empirical[1]
pp.theoretical[0]
fit.plus
fit.minus
fit.ks
fit.kuiper
fit.cramer_von_mises
result.p_value"#,
        &[
            5.0 / 9.0,
            1.5,
            13.0 / 18.0,
            0.25,
            0.25,
            0.25,
            0.25,
            0.5,
            1.0 / 24.0,
            1.0,
        ],
    );
}

#[test]
fn ks_tail_counts_first_exits_and_uses_both_extreme_directions() {
    // Two observations and d=0.4 require one observation in each
    // interval (0.1,0.4) and (0.6,0.9), in either order.
    close(
        r#"use std::stats::gof::*
use std::stats::laws::*
my d = uniform 0 1
my a = ks_one_sample d [0.1,0.2]
my b = ks_one_sample d [0.9,0.8]
ks_finite_sf 2 0.4
ks_finite_sf 2 0.5
ks_finite_sf 1 1.0
a.p_value
b.p_value
a.location
b.location
a.sign
b.sign"#,
        &[0.82, 0.5, 0.0, 0.08, 0.08, 0.2, 0.8, 1.0, -1.0],
    );
}

#[test]
fn an_upper_tail_is_usable_after_the_cdf_has_rounded_to_one() {
    close(
        r#"use std::stats::gof::*
use std::stats::laws::*
my d = normal 0 1
(ks_one_sample d [10]).p_value
(cdf_distances d [10]).anderson_darling"#,
        &[1.523970604832094e-23, 52.23128515051248],
    );
}

#[test]
fn ties_and_large_samples_select_the_asymptotic_tail() {
    assert_eq!(
        roots(
            r#"use std::stats::gof::*
use std::stats::laws::*
my d = uniform 0 1
my a = ks_one_sample d [0.2,0.3]
my b = ks_one_sample d [0.2,0.2]
my c = ks_one_sample d (ppoints 100)
(a.exact,a.ties)
(b.exact,b.ties)
(c.exact,c.ties)
(cdf_distances d [0.0,1.0]).anderson_darling
ppoints 0"#
        ),
        [
            "(true, false)",
            "(false, true)",
            "(false, false)",
            "inf",
            "[]"
        ]
    );
}

#[test]
fn invalid_plot_inputs_and_incoherent_probabilities_abort() {
    for (call, reason) in [
        ("qq_normal []", "empty sample"),
        ("plotting_positions 1 5", "offset"),
        ("ppoints (-2)", "negative sample size"),
        ("ks_finite_sf 0 0.5", "finite KS"),
        ("ks_finite_sf 1001 0.5", "finite KS"),
        ("ks_finite_sf 5 1.1", "probability outside"),
        ("kolmogorov_sf (-0.1)", "Kolmogorov distance"),
        (
            "ks_one_sample (continuous id id id id) [0.1]",
            "inconsistent CDF",
        ),
        (
            "pp_plot (continuous id rev id rev) [0.2,0.3]",
            "nonmonotone",
        ),
    ] {
        let source = format!(
            "use std::stats::gof::*\nuse std::stats::laws::*\nmy id x = x\nmy rev x = 1.0-x\n{call}"
        );
        let r = execute(&source, &mut Vec::new());
        assert!(
            matches!(&r,Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}: {r:?}"
        );
    }
}
