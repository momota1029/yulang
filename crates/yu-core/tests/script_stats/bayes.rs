use super::{RunError, close, execute, roots};

#[test]
fn trial_counts_and_posterior_distributions_share_the_existing_roles() {
    close(
        r#"use std::stats::bayes::*
use std::stats::methods::*
use std::stats::laws::*
my prior = beta_prior 1 1
my a = [true,false,true].beta_update prior
my b = (counted_trials 2 3).beta_update prior
prior.mean
a.mean
b.mean
a.summary.variance
interval_probability b 0.0 0.5
(a.predictive 2).pmf 1
((gamma_prior 1 1).update 3 3).mean"#,
        &[0.5, 0.6, 0.6, 0.04, 0.3125, 0.4, 1.0],
    );
}

#[test]
fn normal_updates_preserve_empty_samples_and_allow_distinct_predictive_laws() {
    close(
        r#"use std::stats::bayes::*
my base = normal_prior 0 2 2
my known = base.update [2,4,6]
my joint = (normal_inverse_gamma 0 1 2 3).update [2,4,6]
(base.update []).summary.sd
known.mean
known.summary.sd
known.cdf 3
known.predictive.cdf 3
joint.mean_law.cdf 3
(joint.update []).summary.scale
joint.predictive.cdf 3"#,
        &[2.0, 3.0, 1.0, 0.5, 0.5, 0.5, 13.0, 0.5],
    );
}

#[test]
fn the_dirichlet_predictive_counts_marginalize_the_other_categories() {
    close(
        r#"use std::stats::bayes::*
my model = (dirichlet_prior [1,1,1]).update [0,1,2]
model.mean[2]
model.predictive.pmf 2
(model.marginal 2).cdf 0.5
(model.predictive_counts 2 2).pmf 2
ddirichlet_multinomial [1,2,3] [0,0,2]
dmultinom [0,1] [1,0]
dmultinom [0,1] [0,0]
ddirichlet [1,1,1] [0.5,0.2,0.3]"#,
        &[0.5, 0.5, 0.5, 2.0 / 7.0, 2.0 / 7.0, 0.0, 1.0, 2.0],
    );
}

#[test]
fn random_probability_and_count_vectors_can_be_resumed_without_resampling() {
    let source = r#"use std::stats::bayes::*
my d = dirichlet_prior [0.25,1,4]
my x = d.draw 42 2
my y = d.draw x.seed 3
my z = d.draw 42 5
x.values+y.values
z.values
y.seed
z.seed
my a = rmultinom 42 2 6 [0,2,1]
my b = rmultinom a.seed 1 6 [0,2,1]
my c = rmultinom 42 3 6 [0,2,1]
a.values+b.values
c.values
b.seed
c.seed
(rmultinom 42 1 0 [2,5,0]).values
(rmultinom 42 2 8 [1]).values
(d.draw 42 0).seed"#;
    let values = roots(source);
    for i in [0, 2, 4, 6] {
        assert_eq!(values[i], values[i + 1]);
    }
    assert_eq!(&values[8..], ["[[0, 0, 0]]", "[[8], [8]]", "42"]);
}

#[test]
fn invalid_counts_exposure_and_probability_vectors_stop() {
    for (call, reason) in [
        ("(beta_prior 1 1).update 4 3", "success or trial"),
        ("(gamma_prior 1 1).update 4 0", "positive parameter"),
        ("normal_inverse_gamma 0 2 3 0", "positive parameter"),
        ("dirichlet_prior [2]", "at least two"),
        ("dirichlet_prior [1,0]", "concentration"),
        ("(dirichlet_prior [2,1]).update [1]", "unequal"),
        (
            "((dirichlet_prior [2,1]).marginal 2).cdf 0.5",
            "category index",
        ),
        ("dmultinom [0.3,0.5] [1,2]", "summing to one"),
        ("dmultinom [0.5,0.5] [1,-2]", "negative count"),
        ("ddirichlet [1,1] [0,1]", "positive parameter"),
        ("rmultinom 42 5 (-1) [1,2]", "negative draw or trial"),
    ] {
        let source = format!("use std::stats::bayes::*\n{call}");
        let r = execute(&source, &mut Vec::new());
        assert!(
            matches!(&r,Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}: {r:?}"
        );
    }
}
