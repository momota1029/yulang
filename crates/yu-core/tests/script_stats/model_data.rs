use super::{RunError, close, execute};

const TABLE: &str = r#"use std::stats::methods::*
use std::stats::model::*
use std::stats::prediction::*
use std::stats::table::*
my t = delimited "," "y,x,group\n3,0,A\n1,0,B\n5,1,A\n4,1,B\n7,2,A\n7,2,B\n9,3,A\n10,3,B\n15,NA,A\nNA,2,C"
my test = delimited "," "group,x\nA,4\nNA,2\nB,1"
"#;

#[test]
fn model_rows_keep_training_levels_and_apply_products_after_reordering_headers() {
    let program = r#"my data = (t.model_frame 0 [1] [2]).interact 1 2
my fit = data.fit lm
my pred = data.predict_on (as_predictor fit) test
my out = data.aligned fit.fitted
data.total
data.indices[7]
data.design.width
data.design.blocks[2][0]
data.design.products[0][1]
fit.coefficients[0]
fit.coefficients[1]
fit.coefficients[2]
fit.coefficients[3]
pred.indices[1]
pred.values[0]
pred.values[1]
out.missing_count
(data.transform [["group","x"],["B","3"]]).rows[0][2]
builtin::length (data.transform [["group","x"]]).indices"#;
    close(
        &format!("{TABLE}{program}"),
        &[
            10., 7., 3., 2., 1., 3., 2., -2., 1., 2., 11., 4., 2., 3., 0.,
        ],
    );
}

#[test]
fn intercept_only_and_column_restoration_do_not_confuse_true_zero_with_a_gap() {
    let program = r#"my s = t.model_frame 0 [] []
my col = [2.0,0.0,8.0].restore_column 5 [4,1,3]
my xs = col.observed
builtin::length s.rows[0]
builtin::length s.y
(s.fit lm).coefficients[0]
(s.transform test).indices[2]
col.missing_count
xs[0]
xs[1]
xs[2]
(t.numeric_column_at 1).missing_count
(t.complete_rows_at [1,0]).indices[7]"#;
    close(
        &format!("{TABLE}{program}"),
        &[0., 9., 61. / 9., 2., 2., 0., 8., 2., 1., 7.],
    );
}

#[test]
fn check_indices_headers_coding_and_unknown_levels_before_prediction() {
    for (call, reason) in [
        ("t.column_at (-1)", "column index"),
        ("t.required_column_at 0", "missing value"),
        ("t.numeric_column_at 3", "column index"),
        ("t.model_frame 0 [0] [2]", "duplicate column"),
        ("t.model_frame 0 [1] [1]", "duplicate column"),
        (
            "(t.model_frame 0 [1] [2]).transform [[\"group\",\"x\"],[\"C\",\"2\"]]",
            "unknown factor",
        ),
        (
            "(t.model_frame 0 [1] [2]).transform [[\"x\"],[\"2\"]]",
            "unknown column",
        ),
        ("(t.model_frame 0 [1] [2]).interact 0 1", "selected input"),
        (
            "((t.model_frame 0 [1] [2]).interact 1 2).interact 2 1",
            "repeated interaction",
        ),
        (
            "t.contrasted_frame (\\i k -> [[1],[1]]) 0 [1] [2]",
            "rank deficient",
        ),
        (
            "[[\"x\",\"y\"],[\"NA\",\"bad\"]].model_frame 1 [0] []",
            "invalid number",
        ),
        ("[1,2].restore_column 2 [1,1]", "repeated row"),
    ] {
        let result = execute(&format!("{TABLE}{call}"), &mut Vec::new());
        assert!(
            matches!(&result,Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}: {result:?}"
        );
    }
}
