use super::{RunError, close, execute, roots};

#[test]
fn empirical_class_priors_and_both_covariance_divisors_have_visible_effects() {
    // The class means 1 and 3 share sample variance 1. Their maximum
    // likelihood variance is 2/3. At 1 the log odds are 2 and 3.
    close(
        r#"use std::stats::methods::*
my x = [[0],[1],[2],[2],[3],[4]]
my y = ["b","b","b","a","a","a"]
my test = [[1],[2]]
my a = x.lda y
my b = x.qda y
my changed = a.with_priors [1,3]
(a.predict_proba test)[0][0]
(b.predict_proba test)[0][0]
((x.lda_mle y).predict_proba test)[0][0]
((x.qda_mle y).predict_proba test)[0][0]
(changed.predict_proba test)[1][0]
(a.predict_proba test)[1][0]
(a.predict_log_proba [[1.0e150]])[0][0]"#,
        &[
            1.0 / (1.0 + (-2.0f64).exp()),
            1.0 / (1.0 + (-2.0f64).exp()),
            1.0 / (1.0 + (-3.0f64).exp()),
            1.0 / (1.0 + (-3.0f64).exp()),
            0.25,
            0.5,
            -2.0e150,
        ],
    );
}

#[test]
fn the_determinant_term_distinguishes_equal_centroids() {
    close(
        r#"use std::stats::methods::*
my x = [[-1],[0],[1],[-2],[0],[2]]
my y = ["first","first","first","second","second","second"]
my a = x.lda y
my b = x.qda y
(a.predict_proba [[0]])[0][0]
(b.predict_proba [[0]])[0][0]
(b.with_priors [1,2]).score [[4]] ["second"]"#,
        &[0.5, 2.0 / 3.0, 1.0],
    );
}

#[test]
fn classifiers_keep_the_first_seen_order_and_handle_empty_test_data() {
    assert_eq!(
        roots(
            r#"use std::stats::methods::*
my x = [[0,0],[1,1],[3,3],[4,4]]
my y = ["z","z","a","a"]
my a = x.shrinkage_lda 0.5 y
my b = x.shrinkage_qda 0.5 y
a.class_levels
b.class_levels
a.predict [[1,1],[4,4]]
b.predict [[0,1],[4,3]]
b.predict_proba []"#
        ),
        [
            r#"["z", "a"]"#,
            r#"["z", "a"]"#,
            r#"["z", "a"]"#,
            r#"["z", "a"]"#,
            "[]"
        ]
    );
}

#[test]
fn invalid_training_data_and_prior_weights_are_diagnosed() {
    for (call, reason) in [
        ("(lda [[1],[2]] [\"a\",\"a\"]).summary", "two classes"),
        (
            "(qda [[1],[2],[4]] [\"a\",\"a\",\"b\"]).summary",
            "two rows",
        ),
        ("(lda [[1,1],[2,2],[3,3],[4,4]] labels).summary", "singular"),
        ("(m.with_priors [1,0]).summary", "positive class weights"),
        ("(m.with_priors [2]).summary", "unequal"),
        ("(shrinkage_qda 1.1 x labels).summary", "outside"),
        ("m.predict [[1,2]]", "unequal"),
    ] {
        let source = format!(
            "use std::stats::discriminant::*\nmy labels = [\"a\",\"a\",\"b\",\"b\"]\nmy x = [[0],[2],[3],[4]]\nmy m = qda x labels\n{call}"
        );
        let r = execute(&source, &mut Vec::new());
        assert!(
            matches!(&r,Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}: {r:?}"
        );
    }
}
