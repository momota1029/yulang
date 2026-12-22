use super::{RunError, close, execute, roots};

#[test]
fn pair_order_is_preserved_through_adjustment_and_repeated_estimates() {
    assert_eq!(
        roots(
            r#"use std::stats::methods::*
use std::stats::infer::*
my groups = [[1,2],[3,4],[5,6]]
my result = groups.pairwise welch_t
result.first
result.second
result.estimate
groups.pairwise_common_t.estimate
groups.pairwise_mann_whitney.estimate
groups.dunn_test.estimate"#
        ),
        [
            "[0, 0, 1]",
            "[1, 2, 2]",
            "[-2.0, -4.0, -2.0]",
            "[-2.0, -4.0, -2.0]",
            "[-1.0, -1.0, -1.0]",
            "[-2.0, -4.0, -2.0]"
        ]
    );
    let p = 1.0 - 2.0 / 5_f64.sqrt();
    let q = 1.0 - 4.0 / 17_f64.sqrt();
    close(
        r#"use std::stats::methods::*
use std::stats::infer::*
my groups = [[1,2],[3,4],[5,6]]
my ps = (groups.pairwise welch_t).p_value.holm
ps[0]
ps[1]
ps[2]"#,
        &[2.0 * p, 3.0 * q, 2.0 * p],
    );
}

#[test]
fn multiplicity_keeps_ties_tiny_probabilities_and_empty_families() {
    close(
        r#"use std::stats::methods::*
my h = [0.05,0.01,0.1,0.95].hommel
h[0]
h[1]
h[2]
h[3]
[1e-30,1.0].sidak[0]
[0.3,1.0,0.3].holm_sidak[2]"#,
        &[0.15, 0.04, 0.2, 0.95, 2e-30, 1.0 - 0.7_f64.powi(3)],
    );
    assert_eq!(roots("use std::stats::adjust::*\nhommel []"), ["[]"]);
}

#[test]
fn summaries_flags_and_user_types_support_the_same_proportion_methods() {
    close(
        r#"use std::stats::methods::*
struct batch {ok:int, failed:int} with:
    impl TrialCounts:
        pub b.successes = b.ok
        pub b.trials = b.ok+b.failed
my a = batch {ok:3, failed:1}
my b = [true,false,false,false]
my c = counted_trials 1 4
(a.odds_ratio_interval 0.95 b).estimate
(a.risk_ratio_interval 0.95 c).estimate
(a.proportion_difference_interval 0.95 b).estimate
(c.proportion_test a).estimate
([false,false].wilson_interval 0.95).lower
([true,true].binomial_interval 0.95).upper"#,
        &[9.0, 3.0, 0.5, -0.5, 0.0, 1.0],
    );
}

#[test]
fn equivalence_uses_the_larger_tail_and_effects_retain_their_sign() {
    let p = 0.5 * (1.0 - (3.0_f64 / 5.0).sqrt());
    close(
        r#"use std::stats::methods::*
use std::stats::effects::*
my test = ([-1,0,1].t_test 0).tost (-1) 2
test.p_value
test.p_lower
[3,3].cliffs_delta [3,3,3]
[1,1,2].cliffs_delta [1,2,2]
[[1,2],[1,2]].anova_effects.omega_squared
(poisson_interval 0.95 0 2).upper"#,
        &[p, p, 0.0, -1.0 / 3.0, -1.0 / 3.0, -0.025_f64.ln() / 2.0],
    );
}

#[test]
fn undefined_contrasts_and_unestimable_ratios_are_rejected() {
    for (call, reason) in [
        ("counted_trials 4 3", "success or trial"),
        ("[0.1,-0.1].hommel", "probability outside"),
        ("[[1,2]].pairwise_common_t", "need two groups"),
        ("[[1,1],[1,1]].dunn_test", "positive parameter"),
        ("([1,2,3].t_test 0).tost 2 1", "equivalence bounds"),
        (
            "[true].odds_ratio_interval 0.95 [true,false]",
            "positive cells",
        ),
        (
            "[false].risk_ratio_interval 0.95 [true]",
            "positive parameter",
        ),
        ("[[0,1],[0,3]].contingency_residuals", "positive parameter"),
    ] {
        let r = execute(
            &format!("use std::stats::methods::*\n{call}"),
            &mut Vec::new(),
        );
        assert!(
            matches!(&r, Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}: {r:?}"
        );
    }
}
