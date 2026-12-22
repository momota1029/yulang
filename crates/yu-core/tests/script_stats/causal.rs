use super::{RunError, close, execute, roots};

#[test]
fn propensity_diagnostics_keep_constant_columns_and_make_trimming_explicit() {
    assert_eq!(
        roots(
            r#"use std::stats::methods::*
my d = [0,1,0,1]
my p = [0.04,0.8,0.2,0.99]
my x = [[2,1,0],[4,1,1],[5,1,0],[7,1,1]]
my balance = x.balance_table [1,1,1,1] d
balance.standardized_columns
balance.difference
p.propensity_support 0.1
(d.ipw_att p [1,2,3,4]).treated_mean"#
        ),
        ["[0]", "[2.0, 0.0, 1.0]", "[1, 2]", "3.0"]
    );
}

#[test]
fn cross_fitting_never_trains_on_a_held_out_outcome() {
    close(
        r#"use std::stats::methods::*
my average x labels test = test.map: \_ -> labels.mean
my x = [[1],[2],[3],[4],[5],[6],[7],[8]]
my d = [1,0,1,0,1,0,1,0]
my ids = [0,0,1,1,0,0,1,1]
my y = [100,99,6,1,7,0,8,3]
my f = x.crossfit_nuisance ids average average d y
f.treated[0]
f.control[1]
f.propensity[0]
f.treated[2]
f.control[3]
my a = d.aipw_ate f.propensity f.treated f.control y
a.estimate
a.influence.sum
my t = d.aipw_att f.propensity f.control y
t.estimate
t.influence.sum
my c = d.aipw_atc f.propensity f.treated y
c.estimate
c.influence.sum"#,
        &[7., 2., 0.5, 53.5, 49.5, 4.5, 0., 4.5, 0., 4.5, 0.],
    );
}

#[test]
fn paired_differences_cancel_time_invariant_unit_effects() {
    close(
        r#"use std::stats::causal::*
my d = [0,0,0,1,1,1]
my a = difference_in_differences d [1,2,3,4,5,6] [3,3,6,7,9,11]
my b = difference_in_differences d [21,0,1,5,5,4] [23,1,4,8,9,9]
a.estimate
a.stderr
a.test.df
a.estimate-b.estimate
a.stderr-b.stderr
my c = repeated_did [0,0,0,0,1,1,1,1] [0,0,1,1,0,0,1,1] [1,3,4,6,2,4,9,11]
c.estimate
c.stderr
c.test.df"#,
        &[2., (2.0_f64 / 3.).sqrt(), 4., 0., 0., 4., 2., 4.],
    );
}

#[test]
fn effect_models_do_not_silently_clip_scores_or_drop_groups() {
    for (call, reason) in [
        ("ate_weights d [1,0.5,0.5,0.5]", "propensity"),
        ("att_weights d [0.1,0.1,0,0.8]", "propensity"),
        ("ipw_atc [1,1,1,1] p y", "treated and control"),
        ("aipw_ate d p [2] y y", "unequal column"),
        ("aipw_att [0,0,1,2] p y y", "binary"),
        ("propensity_support 0.5 p", "overlap bound"),
        ("weighted_effect [-1,1,1,1] d y", "negative weight"),
        ("crossfit_aipw 30 [0,0,1,1] rows d y", "treated and control"),
        ("repeated_did d [0,1,0,1] y", "per cell"),
        ("(difference_in_differences d y y).test", "zero variance"),
    ] {
        let src = format!(
            "use std::stats::causal::*\nmy d = [0,0,1,1]\nmy p = [0.1,0.2,0.7,0.8]\nmy y = [0,1,2,4]\nmy rows = [[1],[2],[3],[4]]\n{call}"
        );
        let r = execute(&src, &mut Vec::new());
        assert!(
            matches!(&r, Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}: {r:?}"
        );
    }
}
