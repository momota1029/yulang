use super::{RunError, close, execute, roots};

#[test]
fn tied_scores_produce_a_single_step_and_calibration_includes_endpoints() {
    assert_eq!(
        roots(
            r#"use std::stats::methods::*
my y = [1,0,1,0]
my p = [1,0.5,0.5,0]
my c = y.roc_curve p
my pr = y.precision_recall_curve p
my b = y.calibration_curve 2 p
c.fpr
c.tpr
c.fpr.auc c.tpr
pr.thresholds
pr.recall
b.counts
b.ece
(y.youden_threshold p).threshold"#
        ),
        [
            "[0.0, 0.0, 0.5, 1.0]",
            "[0.0, 0.5, 1.0, 1.0]",
            "0.875",
            "[0.0, 0.5, 1.0]",
            "[1.0, 1.0, 0.5, 0.0]",
            "[3, 1]",
            "0.0",
            "1.0"
        ]
    );
}

#[test]
fn user_classifier_and_models_share_label_order_and_resolve_ties_stably() {
    assert_eq!(
        roots(
            r#"use std::stats::methods::*
use std::stats::learners::*
struct external_model {names:list str} with:
    impl Classifier:
        pub m.nclasses = builtin::length m.names
        pub m.class_name i = m.names[i]
my read_labels model = model.decode_predictions [[2,2],[1,3]]
my other = external_model {names:["z","a"]}
my x = [[1],[3],[5],[7]]
my y = ["z","a","a","z"]
my classifier = x.knn_classifier 2 y
my fit = x.knn_regressor 2 [3,6,4,9]
read_labels other
read_labels classifier
classifier.neighbors [[4],[2]]
classifier.predict [[2],[4]]
classifier.predict_proba [[2],[4]]
fit.predict [[2],[4]]"#
        ),
        [
            r#"["z", "a"]"#,
            r#"["z", "a"]"#,
            "[[1, 2], [0, 1]]",
            r#"["z", "a"]"#,
            "[[0.5, 0.5], [0.0, 1.0]]",
            "[4.5, 5.0]"
        ]
    );
}

#[test]
fn prediction_only_classes_and_undefined_agreement_are_kept() {
    assert_eq!(
        roots(
            r#"use std::stats::methods::*
my r = ["x","x","y"].classification_report ["x","z","y"]
my trivial = ["x"].classification_report ["x"]
r.levels
r.cells
r.balanced_accuracy
trivial.kappa
trivial.matthews"#
        ),
        [
            r#"["x", "y", "z"]"#,
            "[[1, 0, 1], [0, 1, 0], [0, 0, 0]]",
            "0.75",
            "opt::nil",
            "opt::nil"
        ]
    );
}

#[test]
fn log_scores_preserve_small_loss_when_probabilities_round_to_one() {
    close(
        r#"use std::stats::methods::*
my levels = ["a","b"]
["a"].cross_entropy_logits levels [[0,-45]]
["b"].cross_entropy_logits levels [[1000,-1000]]
["a"].multiclass_brier levels [[0.75,0.25]]
my m = [[1],[3],[5],[7]].gaussian_nb_smoothing 0 ["a","a","b","b"]
(m.predict_proba [[4]])[0][1]
(m.predict_log_proba [[5]])[0][0]"#,
        &[
            (-45.0_f64).exp().ln_1p(),
            2000.0,
            0.125,
            0.5,
            -4.0_f64.exp().ln_1p(),
        ],
    );
}

#[test]
fn invalid_labels_probabilities_and_neighborhoods_are_detected() {
    for (call, reason) in [
        (
            r#"["x"].multiclass_log_loss ["a","b"] [[0.5,0.5]]"#,
            "unknown factor level",
        ),
        (
            r#"["a"].multiclass_brier ["a","a"] [[0.5,0.5]]"#,
            "repeated factor level",
        ),
        (
            r#"["a"].multiclass_roc_auc ["a","b"] [[0.5,0.6]]"#,
            "sum to one",
        ),
        (r#"[[1]].knn_classifier 2 ["a"]"#, "neighbor count"),
        (r#"[[3],[3]].gaussian_nb ["a","b"]"#, "positive parameter"),
        ("[1,1].roc_curve [0,1]", "needs both classes"),
        ("[1,0,1].auc [1,2,3]", "non-monotone"),
    ] {
        let r = execute(
            &format!("use std::stats::methods::*\n{call}"),
            &mut Vec::new(),
        );
        assert!(
            matches!(&r,Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}: {r:?}"
        );
    }
}
