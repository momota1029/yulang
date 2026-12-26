//! Weighted count mixtures use one log-normalization per row.
use super::{RunError, execute, roots};

const USE: &str = r#"use std::bioc::dmm::*
my x = [[28,1],[25,2],[18,4],[2,20],[1,25],[3,18]]
my m = count_mixture [2.0,2.0] [[3.0,1.0],[1.0,3.0]]
"#;

#[test]
fn empty_observation_returns_the_prior_and_equal_scores_pick_the_first_group() {
    let code = r#"my p = [[0,0],[1,1],[9,0],[0,9]].predict_dmm m
(m.weights,m.dmm_means,m.dmm_totals)
(p.labels,p.posterior[0],p.log_prob[0],p.posterior[1])
my fixed = count_mixture [0.0,2.0] m.alpha
my r = x.predict_dmm fixed
(r.labels,r.posterior[2],(x.score_dmm fixed).laplace)
"#;
    assert_eq!(
        roots(&format!("{USE}{code}")),
        [
            "([0.5, 0.5], [[0.75, 0.25], [0.25, 0.75]], [4.0, 4.0])",
            "([0, 0, 0, 1], [0.5, 0.5], 0.0, [0.5, 0.5])",
            "([1, 1, 1, 1, 1, 1], [0.0, 1.0], opt::nil)",
        ]
    );
}

#[test]
fn large_counts_avoid_factorial_cancellation_and_raw_likelihood_underflow() {
    let code = r#"my n = 2000000000
my uniform = count_mixture [1.0] [[1.0,1.0]]
my p = [[0,n],[1,n-1],[1000000000,1000000000]].predict_dmm uniform
my near v = v > -21.416413019 and v < -21.416413017
(near p.log_prob[0],near p.log_prob[1],near p.log_prob[2])
my peaked = count_mixture [1.0,1.0] [[1.0,10000.0],[2.0,10000.0]]
my r = [[n,0]].predict_dmm peaked
(r.log_prob[0] < -10000.0,r.labels,r.posterior[0][1] > 0.999)
"#;
    assert_eq!(
        roots(&format!("{USE}{code}")),
        ["(true, true, true)", "(true, [1], true)"]
    );
}

#[test]
fn restart_from_the_last_update_and_recompute_the_final_posterior() {
    let code = r#"my early = x.fit_dmm_from 1 1.0e-8 m
my f = x.fit_dmm_from 30 1.0e-8 early.model
my p = x.predict_dmm f.model
my before = x.score_dmm m
(early.iterations,early.converged,early.scores.nle < before.nle)
(f.converged,f.labels,f.scores.nle < early.scores.nle)
(p.labels == f.labels,p.posterior[0][1] == f.posterior[0][1])
(f.scores.nle > 27.37115914,f.scores.nle < 27.37115916)"#;
    assert_eq!(
        roots(&format!("{USE}{code}")),
        [
            "(1, false, true)",
            "(true, [0, 0, 0, 1, 1, 1], true)",
            "(true, true)",
            "(true, true)",
        ]
    );
}

#[test]
fn compare_in_input_order_skip_unscored_candidates_and_preserve_missing_choice() {
    let code = r#"my pick (s:dmm_criteria) = if s.aic > 28.0: just s.bic else: nil
my skip (s:dmm_criteria):opt float = nil
my size (r:dmm_comparison) = case r.selected:
    nil -> 0
    just f -> builtin::length f.model.weights
my all = x.select_dmm 4 [2,1]
(all.groups,all.converged,size all)
size: x.select_dmm_by pick 4 [1,2]
size: x.select_dmm_by skip 4 [1]"#;
    assert_eq!(
        roots(&format!("{USE}{code}")),
        ["([2, 1], [true, true], 1)", "2", "0"]
    );
}

#[test]
fn reject_invalid_counts_mixtures_and_controls_before_fitting() {
    for (call, reason) in [
        ("count_mixture [1.0] m.alpha", "mixture size"),
        ("count_mixture [-1.0,2.0] m.alpha", "negative weight"),
        ("count_mixture [0.0,0.0] m.alpha", "positive parameter"),
        ("count_mixture [1.0] [[1.0,0.0]]", "positive parameter"),
        (
            "count_mixture [1.0,1.0] [[1.0,1.0],[1.0]]",
            "ragged concentrations",
        ),
        ("[[2,3,1]].predict_dmm m", "wrong count table width"),
        ("[[2,3],[1]].predict_dmm m", "ragged count table"),
        ("[[3,-1]].predict_dmm m", "nonnegative counts"),
        ("[[9007199254740992,1]].predict_dmm m", "row total"),
        ("[[0,0]].fit_dmm 1 1", "positive count"),
        ("x.fit_dmm_from 0 0.1 m", "iteration limit"),
        ("x.fit_dmm_with 2 0.0 1 2", "positive parameter"),
        ("x.select_dmm 1 []", "no candidate"),
        ("x.dmm_start 5 7", "mixture size"),
    ] {
        let result = execute(&format!("{USE}{call}"), &mut Vec::new());
        assert!(
            matches!(&result, Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}\n{result:?}"
        );
    }
}
