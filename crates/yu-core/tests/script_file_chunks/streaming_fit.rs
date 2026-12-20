//! Examples 21 and 22. Known coefficients and predictions are independent of
//! the script's update steps and elementary function approximations.
use super::{Prelude, RunError, native::run_files};
use yu_core::effect::nominal::syntax::script::Script;

const TRAIN: &str = include_str!("../../../../examples/fit-train.csv");
const TEST: &str = include_str!("../../../../examples/fit-test.csv");

const FIXED: &str = include_str!("../../../../examples/21_streaming_fit.yu");
const VARIABLE: &str = include_str!("../../../../examples/22_variable_fit.yu");
const ENTRY: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../examples/22_variable_fit.yu"
);

// Debug builds recursively lower the nested file callbacks. The script
// owns Rc values, so both compilation and inspection run on this stack.
fn with_fit(source: &'static str, test: fn(&Script)) {
    std::thread::Builder::new()
        .stack_size(8 << 20)
        .spawn(move || {
            let image = Prelude::standard()
                .unwrap()
                .compile_at(source.into(), Some(std::path::Path::new(ENTRY)), false)
                .unwrap();
            test(&image)
        })
        .unwrap()
        .join()
        .unwrap_or_else(|e| std::panic::resume_unwind(e));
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

fn coefficients(line: &str, name: &str, expected: impl AsRef<[f64]>) {
    let expected = expected.as_ref();
    let values = line
        .strip_prefix(name)
        .unwrap()
        .strip_suffix(if name.ends_with('[') { ']' } else { ')' })
        .unwrap()
        .split(", ")
        .map(|x| x.parse().unwrap())
        .collect::<Vec<f64>>();
    assert_eq!(values.len(), expected.len());
    for (x, &y) in values.into_iter().zip(expected) {
        near(x, y)
    }
}

#[test]
fn known_models_survive_a_chunk_boundary_and_holdout_changes() {
    with_fit(FIXED, |script| {
        let summary = fit(script, TRAIN, TEST).unwrap();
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
        assert_eq!(fit(script, &padded, &crlf).unwrap(), summary);

        // Both labels are wrong by more than 1,000 log odds. Computing
        // loss from rounded probabilities would produce infinities.
        let changed = fit(script, TRAIN, "1000,0,3002,0\n-1000,0,-2998,1").unwrap();
        let other: Vec<_> = changed.lines().collect();
        assert_eq!(lines[..3], other[..3]);
        near(value(other[4], "RMSE "), 0.);
        near(value(other[5], "mean log loss "), 1000. * 3f64.ln());
        assert_eq!(other[6], "TN FP FN TP (0, 1, 1, 0)");
    });
}

#[test]
fn correlated_features_with_known_empirical_log_odds() {
    with_fit(FIXED, |script| {
        // Odds 1, 1/3, 2, 2/3 are exactly (3/2) * 2^u * 3^(-v).
        let mut train = String::new();
        for (u, v, yes, no) in [(1, 1, 1, 1), (1, 2, 1, 3), (2, 1, 2, 1), (2, 2, 2, 3)] {
            let y = 2.5 - 1.25 * u as f64 + 0.75 * v as f64;
            for i in 0..yes + no {
                train.push_str(&format!("{u},{v},{y:.2},{}\n", u8::from(i < yes)));
            }
        }
        let summary = fit(script, &train, "0.5,0.75,2.4375,1\n-0.5,-0.25,2.9375,0").unwrap();
        let lines: Vec<_> = summary.lines().collect();
        coefficients(lines[0], "linear (", [2.5, -1.25, 0.75]);
        coefficients(lines[1], "logistic (", [1.5f64.ln(), 2f64.ln(), -3f64.ln()]);
        near(value(lines[4], "RMSE "), 0.);
        let z = |u: f64, v: f64| 1.5f64.ln() + u * 2f64.ln() - v * 3f64.ln();
        let loss = ((-z(0.5, 0.75)).exp().ln_1p() + z(-0.5, -0.25).exp().ln_1p()) / 2.;
        near(value(lines[5], "mean log loss "), loss);
        assert_eq!(lines[6], "TN FP FN TP (0, 1, 1, 0)");
    });
}

#[test]
fn bad_inputs_rank_loss_and_iteration_limit_are_distinct() {
    with_fit(FIXED, |script| {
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
            let error = fit(script, train, test).unwrap_err();
            assert!(
                matches!(&error, RunError::Abort(s) if s.as_ref() == why),
                "{error:?} vs {why}"
            );
        }
    });
}

#[test]
fn same_script_accepts_an_intercept_alone_and_more_than_two_predictors() {
    with_fit(VARIABLE, |script| {
        let summary = fit(script, "2,1\n3,1\n2,1\n3,0\n", "2.5,0\n2.5,1").unwrap();
        let lines: Vec<_> = summary.lines().collect();
        coefficients(lines[0], "linear [", &[2.5]);
        coefficients(lines[1], "logistic [", &[3f64.ln()]);
        near(value(lines[4], "RMSE "), 0.);
        assert_eq!(lines[6], "TN FP FN TP (0, 1, 0, 1)");

        let summary = fit(script, TRAIN, TEST).unwrap();
        let lines: Vec<_> = summary.lines().collect();
        coefficients(lines[0], "linear [", &[2., 3., -1.]);
        coefficients(lines[1], "logistic [", &[0., 3f64.ln(), 0.]);
        near(value(lines[4], "RMSE "), 1.);
        near(
            value(lines[5], "mean log loss "),
            -(0.75 * 0.75f64.ln() + 0.25 * 0.25f64.ln()),
        );
        assert_eq!(lines[6], "TN FP FN TP (3, 1, 1, 3)");

        // The signed coordinate rows have odds 2 and 1/2, switching
        // signs between columns. At evaluation all features are active.
        for n in [1, 3, 12] {
            let mut train = String::new();
            let mut linear = vec![2.5];
            let mut logistic = vec![0.];
            let mut test = String::new();
            let mut prediction = 2.5;
            for i in 0..n {
                let sign = if i % 2 == 0 { 1 } else { -1 };
                linear.push((i + 1) as f64);
                logistic.push(sign as f64 * 2f64.ln());
                test.push_str(&format!("{sign},"));
                prediction += (i + 1) as f64 * sign as f64;
                for a in [-1, 1] {
                    let mut row = vec!["0"; n];
                    row[i] = if a == 1 { "1" } else { "-1" };
                    let y = 2.5 + a as f64 * (i + 1) as f64;
                    let yes = if a == sign { 2 } else { 1 };
                    for j in 0..3 {
                        train.push_str(&format!("{},{y},{}\n", row.join(","), u8::from(j < yes)));
                    }
                }
            }
            test.push_str(&format!("{prediction},1"));
            let summary = fit(script, &train, &test).unwrap();
            let lines: Vec<_> = summary.lines().collect();
            coefficients(lines[0], "linear [", &linear);
            coefficients(lines[1], "logistic [", &logistic);
            assert_eq!(lines[2], "logistic passes 5");
            near(value(lines[4], "RMSE "), 0.);
            near(
                value(lines[5], "mean log loss "),
                2f64.powi(-(n as i32)).ln_1p(),
            );
            assert_eq!(lines[6], "TN FP FN TP (0, 0, 0, 1)");
        }
    });
}

#[test]
fn qr_update_includes_the_last_row_on_either_side_of_a_full_batch() {
    with_fit(VARIABLE, |script| {
        // With only an intercept the solutions are the response mean
        // and the empirical log odds. Only the last response is nonzero.
        for n in [127, 128, 129, 257] {
            let mut train = String::new();
            let yes = n * 3 / 4;
            for i in 0..n - 1 {
                train.push_str(if i < yes { "0,1\r\n" } else { "0,0\r\n" });
            }
            train.push_str("129,0");
            let result = fit(script, &train, "0,1").unwrap();
            let mut lines = result.lines();
            coefficients(lines.next().unwrap(), "linear [", [129.0 / n as f64]);
            coefficients(
                lines.next().unwrap(),
                "logistic [",
                [(yes as f64 / (n - yes) as f64).ln()],
            );
        }
    });
}

#[test]
fn variable_width_is_fixed_by_training_and_checked_in_both_files() {
    with_fit(VARIABLE, |script| {
        let malformed = format!("{TRAIN}1,2,3,4,0");
        for (train, test, why) in [
            ("", TEST, "empty training file"),
            ("0", TEST, "inconsistent number of fields"),
            (malformed.as_str(), TEST, "inconsistent number of fields"),
            (TRAIN, "0,1,0", "inconsistent number of fields"),
            (TRAIN, "0,1,2,3,1", "inconsistent number of fields"),
            (
                "0,0,1,0\n1,2,0,1\n2,4,1,1",
                TEST,
                "rank deficient or ill-conditioned design",
            ),
            (
                "-1,1,0\n1,2,1",
                TEST,
                "logistic fit did not converge after 25 passes",
            ),
        ] {
            let error = fit(script, train, test).unwrap_err();
            assert!(
                matches!(&error, RunError::Abort(s) if s.as_ref() == why),
                "{error:?} vs {why}"
            );
        }
    });
}

#[test]
fn numeric_fields_preserve_fractional_places_signs_and_errors() {
    with_fit(VARIABLE, |script| {
        // An intercept of zero and one evaluation row make RMSE the
        // magnitude of the parsed target. Check even the last decimal.
        let zero = "0,1\n0,0\n0,1\n0,1\n";
        for places in 1..=12 {
            let test = format!("-0.{:0places$},0", 1);
            let summary = fit(script, zero, &test).unwrap();
            assert_eq!(
                value(summary.lines().nth(4).unwrap(), "RMSE "),
                1.0 / 10u64.pow(places as u32) as f64,
                "{test}"
            );
        }
        for (field, expected) in [
            ("1e2", 100.),
            ("+2E+3", 2000.),
            ("-1.5e-9", 1.5e-9),
            ("  -0.25E-12  ", 2.5e-13),
            ("1e12", 1.0e12),
        ] {
            let summary = fit(script, zero, &format!("{field},0")).unwrap();
            assert_eq!(
                value(summary.lines().nth(4).unwrap(), "RMSE "),
                expected,
                "{field}"
            );
        }
        let padded = TRAIN.replace("-1,", "　-1.000,").replace('\n', "\r\n");
        assert_eq!(
            fit(script, &padded, TEST).unwrap(),
            fit(script, TRAIN, TEST).unwrap()
        );
        // Identical predictors reuse only a previously validated field.
        // The response still has its own conversion and both cases of
        // exponent marker may occur in the same record.
        let mixed = TRAIN
            .replace("-1,-1,", "-10E-1,-10E-1,")
            .replace("\n1,1,", "\n1e0,1e0,");
        assert_eq!(
            fit(script, &mixed, "1.0,1.0,3E0,1\n1e0,-1E0,5.0,0").unwrap(),
            fit(script, TRAIN, "1,1,3,1\n1,-1,5,0").unwrap()
        );
        for bad in ["bad,bad,0,1", "1,bad,bad,1"] {
            assert!(
                matches!(fit(script, bad, TEST), Err(RunError::Abort(s)) if s.as_ref() == "expected decimal")
            );
        }
        for (field, message) in [
            ("-1000000000001", "number out of range"),
            ("+1000000000001.0", "number out of range"),
            ("0.0000000000001", "invalid decimal"),
            ("1.+1", "invalid decimal"),
            ("1.-1", "invalid decimal"),
            ("1.2.3", "expected decimal"),
            ("1.", "expected decimal"),
            ("1e", "expected decimal"),
            ("1e--2", "expected decimal"),
            ("1e2E3", "expected decimal"),
            // Lowercase e takes precedence, so the fractional part of
            // the mantissa is too long before we reach the exponent.
            ("1.12E3456789012e1", "invalid decimal"),
            ("1.-2E13", "invalid decimal"),
            ("1e 2", "expected decimal"),
            ("1.e2", "expected decimal"),
            ("1e-13", "exponent out of range"),
            ("1e13", "exponent out of range"),
            ("-2e12", "number out of range"),
        ] {
            let err = fit(script, zero, &format!("{field},0")).unwrap_err();
            assert!(
                matches!(&err, RunError::Abort(s) if s.as_ref() == message),
                "{field}: {err:?}"
            );
        }
    });
}

#[test]
fn expanded_decay_agrees_with_the_ordered_fold_at_range_boundaries() {
    let source = r#"use mod fit_stats::decay
my reference (x: float) =
    if x > 750.0: 0.0
    else:
        my $t = x
        my $halves = 0
        for _ in 0..<12:
            if not ($t > 0.25): last
            &t = $t*0.5
            &halves = $halves+1
        my t = $t
        my a = (0..<12).fold 1.0 (\r k -> 1.0-t*r/(12-k))
        (0..<$halves).fold a (\r k -> r*r)
my check (x: float) =
    if not (decay x == reference x): builtin::abort "different decay at %{x}"
my probe() =
    for x in [0.0,1.0e-12,0.25,0.25000000000000006,0.5,1.0,10.0,500.0,740.0,745.0,750.0,751.0]:
        check x
    // Test both sides of every change in the required halving count.
    my $edge = 0.25
    for _ in 0..<12:
        check($edge * 0.9999999999999999)
        check $edge
        check($edge * 1.0000000000000002)
        &edge = $edge * 2.0
    for i in 0..<257:
        check (i/1024.0)
probe()
"#;
    let script = Prelude::standard()
        .unwrap()
        .compile_at(source.into(), Some(std::path::Path::new(ENTRY)), false)
        .unwrap();
    script.run(&mut Vec::new(), 1000).unwrap();
}

#[test]
fn calendar_offsets_and_concentration_units_preserve_predictions() {
    with_fit(VARIABLE, |script| {
        // The four groups have log odds u*log(2) + v*log(3). Recode
        // x as year+u and concentration as (2+v)*unit, keeping y fixed.
        for (year, unit) in [(0, 1.0), (2019, 1.0), (2019, 1e-3), (2019, 1e-12)] {
            let mut train = String::new();
            for (u, v, yes, no) in [(-1, -1, 1, 6), (-1, 1, 3, 2), (1, -1, 2, 3), (1, 1, 6, 1)] {
                let x = year + u;
                let c = (2 + v) as f64 * unit;
                let y = 1 + 2 * u - 3 * v;
                for i in 0..yes + no {
                    train.push_str(&format!("{x},{c:.12},{y},{}\n", u8::from(i < yes)));
                }
            }
            let test = format!(
                "{},{:.12},0,1\n{},{unit:.12},2,0",
                year + 1,
                3. * unit,
                year - 1
            );
            let result = fit(script, &train, &test).unwrap();
            let rows: Vec<_> = result.lines().collect();
            coefficients(rows[0], "linear [", [7. - 2. * year as f64, 2., -3. / unit]);
            let (a, b) = (2f64.ln(), 3f64.ln());
            coefficients(
                rows[1],
                "logistic [",
                [-a * year as f64 - 2. * b, a, b / unit],
            );
            near(value(rows[4], "RMSE "), 0.);
            near(value(rows[5], "mean log loss "), (7f64 / 6.).ln());
            assert_eq!(rows[6], "TN FP FN TP (1, 0, 0, 1)");

            let holdout = fit(script, &train, "2050,12,100,0").unwrap();
            assert!(result.lines().take(3).eq(holdout.lines().take(3)));
        }
    });
}

#[test]
fn backtracking_keeps_the_fit_with_extreme_predictors() {
    with_fit(VARIABLE, |script| {
        // The seventh full step increases training loss from 9.306 to
        // 9.461. The two extreme rows have label residuals below 1e-30.
        let mut train = String::new();
        for (x, yes, no) in [(-99, 1, 0), (-3, 94, 1), (-2, 7, 1), (27, 0, 1)] {
            for i in 0..yes + no {
                train.push_str(&format!("{x},{},{}\n", 2 * x + 1, u8::from(i < yes)));
            }
        }
        let result = fit(script, &train, &train).unwrap();
        let rows: Vec<_> = result.lines().collect();
        let slope = (7f64 / 94.).ln();
        coefficients(rows[0], "linear [", [1., 2.]);
        coefficients(rows[1], "logistic [", [94f64.ln() + 3. * slope, slope]);
        assert_eq!(rows[2], "logistic passes 12");
        near(value(rows[5], "mean log loss "), 0.08155006151164294);
    });
}

#[test]
fn scaling_cannot_repair_a_constant_or_dependent_column() {
    with_fit(VARIABLE, |script| {
        for train in [
            "2019,1,0\n2019,2,1",
            "0.000000000001,1,0\n0.000000000001,2,1",
            "1,2,1,1\n2,4,2,0\n3,6.000000000001,1,0\n4,8,2,1",
        ] {
            let err = fit(script, train, TEST).unwrap_err();
            assert!(
                matches!(&err, RunError::Abort(s) if s.as_ref()=="rank deficient or ill-conditioned design"),
                "{err:?}"
            );
        }
    });
}

#[path = "group_holdout.rs"]
mod group_holdout;

#[path = "fit_report.rs"]
mod fit_report;
