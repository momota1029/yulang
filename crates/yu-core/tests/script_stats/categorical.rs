use super::{RunError, close, execute};

const CONSTANT: &str = r#"use std::stats::methods::*
my levels = [20,-7,310]
my x = [[-1],[0],[1]]
my counts = [[4,2,2],[4,2,2],[4,2,2]]
"#;

#[test]
fn baseline_logits_respect_level_order_and_expand_the_sample_count() {
    let program = r#"my m = x.grouped_multinomial 60 levels counts
m.n
m.parameter_count
m.category_ids[1]
m.coefficients[0]
m.estimates.estimate[3]
(m.predict_proba [[0]])[0][0]
m.predict_category [2]
m.score x [20,20,310]
m.loss x [20,-7,310]
(m.change 0 0 1 x)[1]
(m.marginal_effects x)[0][0]
my confusion = [20,20,-7,310].confusion_counts levels [310,20,-7,-7]
confusion[0][2]
confusion[2][1]"#;
    close(
        &format!("{CONSTANT}{program}"),
        &[
            24.,
            4.,
            -7.,
            -2f64.ln(),
            0.,
            0.5,
            20.,
            2. / 3.,
            5. * 2f64.ln() / 3.,
            0.,
            0.,
            1.,
            1.,
        ],
    );
}

#[test]
fn ordered_models_remove_the_intercept_and_restore_reported_thresholds() {
    let program = r#"my m = x.grouped_ordinal_logit 80 levels counts
m.parameter_count
m.coefficients[0]
m.coefficients[1]
m.coefficients[2]
if m.ordered and m.converged: 1 else: 0
my p = x.grouped_ordinal_probit 80 levels counts
p.coefficients[2]
p.fitted[0][2]
if p.probit: 1 else: 0"#;
    close(
        &format!("{CONSTANT}{program}"),
        &[3., 0., 0., 3f64.ln(), 1., 0.6744897501960817, 0.25, 1.],
    );
}

#[test]
fn categorical_fits_handle_ordered_extreme_tails_without_rounding_to_zero_before_logging() {
    let program = r#"my y = [[6,2,1],[4,5,4],[1,2,6]]
my m = x.grouped_ordinal_probit 120 levels y
my lp = m.predict_log_proba [[-200],[200]]
if lp[0][1] < -1000.0 and lp[1][1] < -1000.0: 1 else: 0
if lp[0][2] < lp[0][1] and lp[1][0] < lp[1][1]: 1 else: 0
my changes = m.change 0 (-1.0) 1.0 x
changes[0]+changes[1]+changes[2]
if (x.grouped_ordinal_logit 1 levels y).converged: 1 else: 0"#;
    close(&format!("{CONSTANT}{program}"), &[1., 1., 0., 0.]);
}

#[test]
fn categorical_regression_rejects_bad_levels_counts_and_separated_responses() {
    for (call, reason) in [
        (
            "x.multinomial_logit 10 [1] [1,1,1]",
            "at least two categories",
        ),
        ("x.multinomial_logit 10 [1,1] [1,1,1]", "duplicate category"),
        ("x.ordinal_logit 10 [1,2] [1,1,3]", "unknown category"),
        ("x.ordinal_probit 10 [1,2] [1,1,1]", "unobserved"),
        (
            "x.grouped_multinomial 10 [1,2] [[3,2],[3,0],[-1,1]]",
            "negative",
        ),
        (
            "x.grouped_multinomial 10 [1,2] [[1,2],[0,0],[1,2]]",
            "empty category row",
        ),
        (
            "x.grouped_multinomial 10 [1,2] [[4503599627370496,0],[0,4503599627370496],[1,0]]",
            "category total exceeds",
        ),
        ("x.ordinal_logit 90 [1,2] [1,1,2]", "complete separation"),
        (
            "x.multinomial_logit 90 [1,2] [1,1,2]",
            "complete separation",
        ),
        (
            "(x.grouped_multinomial 40 levels counts).change 1 0 1 x",
            "out of range",
        ),
    ] {
        let result = execute(&format!("{CONSTANT}{call}"), &mut Vec::new());
        assert!(
            matches!(&result,Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}: {result:?}"
        );
    }
}

#[test]
fn adding_empirical_probabilities_does_not_erase_the_last_observation() {
    // The first two frequencies sum to one in binary64. The rightmost
    // category still has one observation, giving a finite cut.
    let source = r#"use std::stats::categorical::*
my n = 9007199254740991
my counts = [[4683929878908585,4323269375832405,1]]
my a = grouped_ordinal_logit 60 [1,2,3] [[]] counts
my b = grouped_ordinal_probit 60 [1,2,3] [[]] counts
a.coefficients[1]
a.fitted[0][2]*n
b.fitted[0][2]*n"#;
    close(source, &[9007199254740990f64.ln(), 1., 1.]);
}
