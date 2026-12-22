use super::{RunError, close, execute, roots};

#[test]
fn tails_survive_rounding_and_zero_noncentrality_uses_the_central_law() {
    // df=1 is a squared shifted standard normal. At x=4 and ncp=4
    // the lower probability is Phi(0) - Phi(-4).
    close(
        r#"use std::stats::noncentral::*
use std::stats::dist::*
my c = noncentral_chi_squared 1 4
my f = noncentral_f 2 12 5
c.cdf 4
c.pdf 4
c.cdf 5.0e-324
c.pdf 5.0e-324
snchisq 1 4 144
dnchisq 2 4 0
f.sf 3
f.pdf 3
pncf 3 4 0 1.5 - pf 3 4 1.5
snchisq 2 0 7 - schisq 2 7"#,
        &[
            0.4999683287581669,
            (1.0 + (-8.0f64).exp()) / (4.0 * std::f64::consts::TAU.sqrt()),
            2.0 * f64::from_bits(1).sqrt() * (-2.0f64).exp() / std::f64::consts::TAU.sqrt(),
            (-2.0f64).exp() / (std::f64::consts::TAU.sqrt() * f64::from_bits(1).sqrt()),
            7.619853024160527e-24,
            0.5 * (-2.0f64).exp(),
            0.5239095590119297,
            0.14878527049577314,
            0.0,
            0.0,
        ],
    );
}

#[test]
fn two_sided_tests_include_the_opposite_tail() {
    close(
        r#"use std::stats::power::*
t_power 0.05 0 1 17
t_power 0.05 (-0.5) 1 34
two_sample_t_power 0.05 0.5 1 64 64
power_for_means 0.05 500 [120,130,140,150] 16
proportion_power 0.05 0.6 0.4 80
chisq_power 0.01 3 0 20"#,
        &[
            0.05,
            0.8077775012792738,
            0.801459557922254,
            0.9167216798652214,
            0.7195872699092704,
            0.01,
        ],
    );
}

#[test]
fn the_last_two_powers_bracket_the_target() {
    close(
        r#"use std::stats::methods::*
use std::stats::power::*
my plan = normal_design 0.05 0.5 1
my bounds = plan.sample_size 0.8
my values = plan.powers [31,32]
1.0*bounds.n
bounds.power-values[1]
case bounds.previous:
    just x -> x-values[0]
    nil -> -1.0"#,
        &[32.0, 0.0, 0.0],
    );
}

#[test]
fn clients_can_supply_the_curve_and_its_domain() {
    assert_eq!(
        roots(
            r#"use std::stats::power::*
use std::stats::methods::*
struct plan {start:int} with:
    impl PowerCurve:
        pub p.minimum_n = p.start
        pub p.power_at n = 1.0-1.0/n
my p = plan {start:4}
(p.sample_size 0.75).n
(p.sample_size 0.75).previous
(p.sample_size 0.8).n
(p.sample_size 0.99).n
((design 2 (\n -> if n < 19: 0.1 else: 0.9)).sample_size 0.9).n"#
        ),
        ["4", "opt::nil", "5", "100", "19"],
    );
}

#[test]
fn infeasible_or_invalid_plans_do_not_return_sample_sizes() {
    for (call, reason) in [
        ("dncf 4 5 (-2) 1", "noncentrality"),
        ("snchisq 0 1 1", "positive"),
        ("t_power 0.05 1 2 1", "sample size"),
        ("proportion_power 0.3 0 1 100", "positive"),
        ("sample_size 0.8 (t_design 0.05 0 1)", "not bracketed"),
        ("sample_size 0.8 (design 2 (\\n -> 1.1))", "outside"),
        ("sample_size 1.0 (normal_design 0.05 1 1)", "in (0,1)"),
    ] {
        let src = format!("use std::stats::power::*\nuse std::stats::noncentral::*\n{call}");
        let r = execute(&src, &mut Vec::new());
        assert!(
            matches!(&r,Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}: {r:?}"
        );
    }
}
