//! Example 21. Known coefficients and predictions are independent of
//! the script's update steps and elementary function approximations.
use super::{Prelude, RunError, native::run_files};
use yu_core::effect::nominal::syntax::script::Script;

const TRAIN: &str = include_str!("../../../../examples/fit-train.csv");
const TEST: &str = include_str!("../../../../examples/fit-test.csv");

fn compile() -> Script {
    Prelude::standard()
        .unwrap()
        .compile_script(include_str!("../../../../examples/21_streaming_fit.yu").into())
        .unwrap()
}

fn fit(script: &Script, train: &str, test: &str) -> Result<String, RunError> {
    run_files(script, &[train.as_bytes(), test.as_bytes()])
}

fn near(x: f64, y: f64) {
    assert!((x - y).abs() <= 1e-10 * (1.0 + y.abs()), "{x} vs {y}");
}

fn value(line: &str, name: &str) -> f64 {
    line.strip_prefix(name).unwrap().parse().unwrap()
}

fn coefficients(line: &str, name: &str, expected: [f64; 3]) {
    let values = line
        .strip_prefix(name)
        .unwrap()
        .strip_suffix(')')
        .unwrap()
        .split(", ")
        .map(|x| x.parse().unwrap())
        .collect::<Vec<f64>>();
    assert_eq!(values.len(), 3);
    for (x, y) in values.into_iter().zip(expected) {
        near(x, y)
    }
}

#[test]
fn known_models_survive_a_chunk_boundary_and_holdout_changes() {
    let script = compile();
    let summary = fit(&script, TRAIN, TEST).unwrap();
    let lines: Vec<_> = summary.lines().collect();
    assert_eq!(lines.len(), 7);
    coefficients(lines[0], "linear (", [2., 3., -1.]);
    coefficients(lines[1], "logistic (", [0., 3f64.ln(), 0.]);
    assert_eq!(lines[2], "logistic passes 5");
    assert_eq!(lines[3], "test rows 8");
    near(value(lines[4], "RMSE "), 1.);
    near(
        value(lines[5], "mean log loss "),
        -(0.75 * 0.75f64.ln() + 0.25 * 0.25f64.ln()),
    );
    assert_eq!(lines[6], "TN FP FN TP (3, 1, 1, 3)");

    // Split a valid numeric field across read_chunk calls. The test
    // file uses CRLF and has no final newline.
    let padded = " ".repeat(65535) + TRAIN;
    let crlf = TEST.trim_end().replace('\n', "\r\n");
    assert_eq!(fit(&script, &padded, &crlf).unwrap(), summary);

    // Both labels are wrong by more than 1,000 log odds. Computing
    // loss from rounded probabilities would produce infinities.
    let changed = fit(&script, TRAIN, "1000,0,3002,0\n-1000,0,-2998,1").unwrap();
    let other: Vec<_> = changed.lines().collect();
    assert_eq!(lines[..3], other[..3]);
    near(value(other[4], "RMSE "), 0.);
    near(value(other[5], "mean log loss "), 1000. * 3f64.ln());
    assert_eq!(other[6], "TN FP FN TP (0, 1, 1, 0)");
}

#[test]
fn correlated_features_with_known_empirical_log_odds() {
    // Odds 1, 1/3, 2, 2/3 are exactly (3/2) * 2^u * 3^(-v).
    let mut train = String::new();
    for (u, v, yes, no) in [(1, 1, 1, 1), (1, 2, 1, 3), (2, 1, 2, 1), (2, 2, 2, 3)] {
        let y = 2.5 - 1.25 * u as f64 + 0.75 * v as f64;
        for i in 0..yes + no {
            train.push_str(&format!("{u},{v},{y:.2},{}\n", u8::from(i < yes)));
        }
    }
    let summary = fit(&compile(), &train, "0.5,0.75,2.4375,1\n-0.5,-0.25,2.9375,0").unwrap();
    let lines: Vec<_> = summary.lines().collect();
    coefficients(lines[0], "linear (", [2.5, -1.25, 0.75]);
    coefficients(lines[1], "logistic (", [1.5f64.ln(), 2f64.ln(), -3f64.ln()]);
    near(value(lines[4], "RMSE "), 0.);
    let z = |u: f64, v: f64| 1.5f64.ln() + u * 2f64.ln() - v * 3f64.ln();
    let loss = ((-z(0.5, 0.75)).exp().ln_1p() + z(-0.5, -0.25).exp().ln_1p()) / 2.;
    near(value(lines[5], "mean log loss "), loss);
    assert_eq!(lines[6], "TN FP FN TP (0, 1, 1, 0)");
}

#[test]
fn bad_inputs_rank_loss_and_iteration_limit_are_distinct() {
    let script = compile();
    let separated = "-1,-1,-1,0\n-1,1,-2,0\n1,-1,1,1\n1,1,2,1";
    for (train, test, why) in [
        (
            "1,2,1,1\n2,4,2,0\n3,6,1,0\n4,8,2,1",
            TEST,
            "rank deficient or ill-conditioned design",
        ),
        // Full rank in exact arithmetic. The final pivot is too small
        // compared with the design scale for this example's solver.
        (
            "1,2,1,1\n2,4,2,0\n3,6.000000000001,1,0\n4,8,2,1",
            TEST,
            "rank deficient or ill-conditioned design",
        ),
        ("", TEST, "rank deficient or ill-conditioned design"),
        (
            separated,
            TEST,
            "logistic fit did not converge after 25 passes",
        ),
        (TRAIN, "", "empty evaluation file"),
        ("x,1,2,0", TEST, "expected decimal"),
        ("3.14.1,1,2,0", TEST, "expected decimal"),
        ("1.0000000000001,1,2,0", TEST, "invalid decimal"),
        ("-1000000000001,1,2,0", TEST, "number out of range"),
        ("1,0,2,2", TEST, "expected label 0 or 1"),
        (TRAIN, "1,1,3", "expected u,v,y,label"),
    ] {
        let error = fit(&script, train, test).unwrap_err();
        assert!(
            matches!(&error, RunError::Abort(s) if s.as_ref() == why),
            "{error:?} vs {why}"
        );
    }
}
