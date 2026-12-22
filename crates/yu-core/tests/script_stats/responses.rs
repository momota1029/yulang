use super::{RunError, close, execute, roots};

const IMPORTS: &str = "use std::stats::methods::*\nuse std::stats::glm::*\n";

#[test]
fn integer_columns_test_divisibility_before_converting_any_values_to_float() {
    let program = r#"my t = [["id","count"],["9007199254740993","0"],["-1.50e2","NA"],["+2.1e1","9007199254740992"]]
t.required_integer_column_at 0
(t.count_column_at 1).present
(t.count_column_at 1).observed
[["x"],[".10e1"],["2.00"],["-0.0"]].required_count_column_at 0
[["x"]].required_integer_column_at 0"#;
    assert_eq!(
        roots(&format!("{IMPORTS}{program}")),
        [
            "[9007199254740993, -150, 21]",
            "[true, false, true]",
            "[0, 9007199254740992]",
            "[1, 2, 0]",
            "[]"
        ]
    );
}

#[test]
fn omit_exposure_gaps_before_learning_levels_and_reuse_the_new_time_column() {
    let program = r#"my t = [["y","x","group","hours"],["2","0","A","1"],["3","0","B","2"],
         ["7","NA","A","100"],["1","1","A","1"],["5","1","B","1"],
         ["8","2","A","2"],["8","2","B","1"],["4","3","C","NA"]]
my s = t.exposure_frame 0 3 [1] [2]
my m = s.fit (poisson_exposure 60)
my table = [["group","hours","x"],["A","3","1"],["C","NA","2"],["B","3","1"]]
my p = s.predict_on m table
s.total
s.indices[2]
s.y[2]
s.exposure[2]
s.design.width
(s.aligned m.fitted).missing_count
p.indices[1]
p.values[0]
p.values[1]
builtin::length (s.transform [["hours","x","group"]]).indices"#;
    close(
        &format!("{IMPORTS}{program}"),
        &[8., 3., 1., 1., 2., 2., 2., 6., 12., 0.],
    );
}

#[test]
fn counts_and_trials_predict_different_units_without_a_response_column() {
    let program = r#"my t = [["hits","x","n"],["1","0","2"],["1","1","3"],
        ["NA","2","6"],["3","1","4"],["5","0","NA"]]
my s = t.trial_frame 0 2 [1] []
my c = t.count_frame 0 [1] []
my b = s.fit (binomial_glm 60)
my m = c.fit (poisson_glm 60)
my test = [["x"],["0"],["1"]]
my p = s.predict_on b test
my q = c.predict_on m test
s.trials[2]
s.indices[2]
c.indices[3]
(s.aligned b.fitted).missing_count
p.values[0]
p.values[1]
q.values[0]
q.values[1]"#;
    close(
        &format!("{IMPORTS}{program}"),
        &[4., 3., 4., 2., 0.5, 4. / 7., 3., 2.],
    );
}

#[test]
fn invalid_counts_and_denominators_are_errors_even_on_incomplete_rows() {
    for (call, reason) in [
        (
            r#"[["a"],["1.00000000000000001"]].count_column_at 0"#,
            "noninteger",
        ),
        (r#"[["a"],["-1e-400"]].integer_column_at 0"#, "noninteger"),
        (r#"[["a"],["-1"]].count_column_at 0"#, "expected a count"),
        (
            r#"[["a"],["9007199254740993"]].count_column_at 0"#,
            "expected a count",
        ),
        (
            r#"[["a"],["NA"]].required_count_column_at 0"#,
            "missing integer",
        ),
        (
            r#"[["a"],[""]].required_integer_column_at 0"#,
            "missing integer",
        ),
        (
            r#"[["y","x"],["2.5","NA"]].count_frame 0 [1] []"#,
            "noninteger",
        ),
        (
            r#"[["y","n"],["NA","0"]].trial_frame 0 1 [] []"#,
            "positive trial",
        ),
        (
            r#"[["y","n","x"],["5","4","NA"]].trial_frame 0 1 [2] []"#,
            "invalid success",
        ),
        (
            r#"[["y","t"],["NA","-1"]].exposure_frame 0 1 [] []"#,
            "positive exposure",
        ),
        (
            r#"[["y","t"],["3","NA"]].exposure_frame 0 1 [] []"#,
            "no complete",
        ),
        (
            r#"([["y","t"],["1","2"]].exposure_frame 0 1 [] []).transform [["t"],["0"]]"#,
            "positive exposure",
        ),
        (
            r#"([["y","t"],["1","2"]].exposure_frame 0 1 [] []).transform [["y"],["1"]]"#,
            "unknown column",
        ),
        (
            r#"[["y","n"],["3","4"]].trial_frame 0 1 [1] []"#,
            "duplicate column",
        ),
    ] {
        let result = execute(&format!("{IMPORTS}{call}"), &mut Vec::new());
        assert!(
            matches!(&result,Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}: {result:?}"
        );
    }
}

#[test]
fn missing_labels_are_not_levels_and_predictions_decode_model_ids_in_column_order() {
    let program = r#"use std::stats::categorical::*
my t = [["x","label"],["0","B"],["0",""],["0","A"],["0","A"],["0","C"],
         ["NA","Z"],["1","A"],["1","B"],["1","C"],["1","C"],["2","NA"]]
my s = t.label_frame 1 [0] []
my m = s.fit_in [1,0,2] (multinomial_logit 100)
my next_table = [["x"],["0"],["NA"],["1"]]
my p = s.predict_on m next_table
s.levels
s.indices
(s.probabilities_on m next_table).levels
p.indices
p.ids
p.values"#;
    assert_eq!(
        roots(&format!("{IMPORTS}{program}")),
        [
            r#"["B", "A", "C"]"#,
            "[0, 2, 3, 4, 6, 7, 8, 9]",
            r#"["A", "B", "C"]"#,
            "[0, 2]",
            "[1, 2]",
            r#"["A", "C"]"#,
        ]
    );
}

#[test]
fn check_the_order_before_fitting_and_the_levels_before_decoding() {
    let program = r#"use std::stats::categorical::*
my t = [["label","x"],["A","0"],["B","1"],["C","1"],["B","0"],["A","1"],["B","2"]]
my s = t.label_frame 0 [1] []
my train = ordinal_logit 40
"#;
    for (call, reason) in [
        ("s.fit_in [2,0] train", "wrong number"),
        ("s.fit_in [2,0,0] train", "repeated response"),
        ("s.fit_in [2,0,3] train", "invalid response"),
        ("s.fit_in [-1,0,2] train", "invalid response"),
        (
            r#"[["label","x"],["A","0"],["B","NA"]].label_frame 0 [1] []"#,
            "two response labels",
        ),
        (
            r#"s.predict_on (grouped_multinomial 60 [1,2,3] [[]] [[2,2,1]]) [["x"],["0"]]"#,
            "invalid response",
        ),
    ] {
        let result = execute(&format!("{IMPORTS}{program}{call}"), &mut Vec::new());
        assert!(
            matches!(&result,Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}: {result:?}"
        );
    }
}
