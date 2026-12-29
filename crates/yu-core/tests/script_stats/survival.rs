use super::{RunError, close, execute, roots};

#[test]
fn r_survfit_reference_includes_same_time_censorings_in_the_risk_set() {
    close(
        r#"use std::stats::methods::*
my times = [1,2,2,3,5]
my flags = [true,true,false,true,false]
my fit = times.kaplan_meier flags
my ci = fit.survival_interval 0.95
my m = fit.rmst_interval 0.95 4
my curve = fit.as_survival_curve
ci.lower[0]
ci.upper[1]
m.estimate
m.stderr
curve.restricted_mean 4
curve.conditional_survival 1 3
fit.cumulative_hazard_at 2
times.concordance_index flags [4,3,3,1,0]"#,
        &[
            0.20380926326763926,
            0.8817564073935323,
            2.7,
            0.5069516742254631,
            2.7,
            0.375,
            0.45,
            0.9375,
        ],
    );
}

#[test]
fn tied_events_and_competing_causes_assign_the_lost_mass_once() {
    close(
        r#"use std::stats::survival::*
my a = cumulative_incidence 1 [1,1,1,2,3] [1,2,0,2,1]
my b = cumulative_incidence 2 [1,1,1,2,3] [1,2,0,2,1]
a.incidence[0]
b.incidence[0]
a.survival[0]
a.incidence[2]
b.incidence[2]
a.survival[2]"#,
        &[0.2, 0.2, 0.6, 0.5, 0.5, 0.0],
    );
}

#[test]
fn a_custom_curve_and_a_fitted_step_curve_share_grid_and_conditional_queries() {
    close(
        r#"use std::stats::survival::*
struct lifetime {span:float} with:
    impl SurvivalCurve:
        pub s.survival_probability t = if t < s.span: 1.0-t/s.span else: 0.0
my curve = lifetime {span:8}
my values = survival_values curve [0,2,4,10]
values[1]
values[3]
conditional_survival curve 2 5
my step = step_survival [1,3,5] [0.7,0.6,0.5]
step.survival_probability 0
step.survival_probability 3
restricted_mean 4 step"#,
        &[0.75, 0.0, 0.5, 1.0, 0.6, 3.0],
    );
}

#[test]
fn no_events_and_depleted_risk_sets_have_explicit_endpoint_behavior() {
    let source = r#"use std::stats::survival::*
my a = kaplan_meier [0,2,5] [false,false,false]
my b = kaplan_meier [1,1] [true,true]
survival_quantile 0.9 a
survival_quantile 1 b
at_risk a 2
at_risk a 3
at_risk a 6
(survival_interval 0.95 a).lower
(survival_interval 0.95 b).upper
(rmst_interval 0.95 0 b).estimate
(rmst_interval 0.95 5 a).stderr"#;
    assert_eq!(
        roots(source),
        [
            "opt::nil",
            "opt::just 1.0",
            "2",
            "1",
            "0",
            "[1.0, 1.0, 1.0]",
            "[0.0]",
            "0.0",
            "0.0"
        ]
    );
}

#[test]
fn time_order_bounds_and_comparability_are_checked() {
    for (call, reason) in [
        ("step_survival [1,1] [0.5,0.4]", "increasing times"),
        ("step_survival [1,2] [0.5,0.6]", "nonincreasing"),
        (
            "restricted_mean 3 (step_survival [1,2] [0.5,0.4])",
            "follow-up",
        ),
        (
            "conditional_survival (step_survival [1] [0]) 1 2",
            "undefined",
        ),
        ("survival_quantile 0 (kaplan_meier [1] [true])", "quantile"),
        ("cumulative_incidence 1 [1,2] [1,-1]", "negative event"),
        ("concordance [1,1] [true,true] [2,1]", "no comparable"),
        ("concordance [1,2] [false,true] [2,1]", "no comparable"),
    ] {
        let source = format!("use std::stats::survival::*\n{call}");
        let r = execute(&source, &mut Vec::new());
        assert!(
            matches!(&r,Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}: {r:?}"
        );
    }
}

#[test]
fn restricted_means_accept_both_nominal_curves_and_wider_records() {
    close(
        r#"use std::stats::survival::*
my record = {times:[1.0,2.0],survival:[0.5,0.25],extra:true}
restricted_mean 2 record
restricted_mean 2 (step_survival record.times record.survival)
restricted_mean 2 (kaplan_meier [1,2] [true,false])"#,
        &[1.5, 1.5, 1.5],
    );
}
