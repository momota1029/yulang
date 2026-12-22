use super::{RunError, close, execute};

#[test]
fn balanced_intercept_matches_within_and_between_mean_squares() {
    // Means 2, 5, 8, three observations per group, within MS 1, between MS 27.
    close(
        r#"use std::stats::methods::*
my g = ["a","b","c","b","a","c","c","b","a"]
my y = [1,4,8,6,3,7,9,5,2]
my x = [[],[],[],[],[],[],[],[],[]]
my m = x.random_intercept g y
m.coefficients[0]
m.sigma
m.random_sd
m.intraclass_correlation
m.vcov[0][0]
m.random[0]
m.random[2]
(m.predict_groups ["b","new","c"] [[],[],[]])[1]
(m.predict_groups ["b","new","c"] [[],[],[]])[2]
m.sample_count
m.parameter_count
(x.random_intercept_ml g y).random_sd"#,
        &[
            5.0,
            1.0,
            (26.0_f64 / 3.0).sqrt(),
            26.0 / 29.0,
            3.0,
            -26.0 / 9.0,
            26.0 / 9.0,
            5.0,
            71.0 / 9.0,
            8.0,
            3.0,
            (17.0_f64 / 3.0).sqrt(),
        ],
    );
}

#[test]
fn exact_boundary_and_rescaled_loadings_preserve_predictions() {
    close(
        r#"use std::stats::methods::*
my g = ["a","a","a","b","b","b","c","c","c","d","d","d"]
my x = [[0],[1],[2],[0],[1],[2],[0],[1],[2],[0],[1],[2]]
my flat = [1,3,4,1,2,4,2,2,4,1,3,3]
my boundary = x.random_intercept g flat
boundary.random_sd
boundary.intraclass_correlation
boundary.sigma-(x.lm flat).sigma
boundary.stderr[1]-(x.lm flat).stderr[1]
my y = [1,3,3,6,6,9,9,11,12,2,2,5]
my a = x.random_intercept g y
my b = x.random_slope g (y.map (\_ -> 4.0)) y
a.random_sd-4.0*b.random_sd
a.fitted[3]-b.fitted[3]
(a.group_interval 0.95 ["a"] [[1.5]]).upper[0]-(b.random_interval 0.95 ["a"] [4] [[1.5]]).upper[0]"#,
        &[0.0; 7],
    );
}

#[test]
fn mixed_models_require_identifiable_groups_and_explicit_slope_prediction() {
    for (call, reason) in [
        (
            r#"(x.random_intercept ["a","b","c","d"] y).summary"#,
            "replication",
        ),
        (
            r#"([[0],[0],[1],[1]].random_intercept g y).summary"#,
            "absorb",
        ),
        (r#"(x.random_slope g [1,1] y).summary"#, "unequal"),
        (r#"(x.random_slope g [1,1,0,0] y).summary"#, "positive"),
        (
            r#"(x.random_slope g [1,1,1,1] y).predict_groups ["a"] [[]]"#,
            "loadings",
        ),
    ] {
        let source = format!(
            r#"use std::stats::methods::*
my x = [[],[],[],[]]
my g = ["a","a","b","b"]
my y = [1,2,6,4]
{call}"#
        );
        let r = execute(&source, &mut Vec::new());
        assert!(
            matches!(&r,Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}: {r:?}"
        );
    }
}
