//! Known contrasts, a small-sample t interval and a separated two-group fit.
use super::super::native::run_files_with_options;
use super::{RunError, Script, TEST, TRAIN, VARIABLE, fit, near, value, with_fit};

const REPORT: &str = "--report";

fn run(script: &Script, train: &str, test: &str, opts: &[&str]) -> String {
    run_files_with_options(script, &[train.as_bytes(), test.as_bytes()], &[], opts).unwrap()
}

fn line<'a>(output: &'a str, prefix: &str) -> &'a str {
    output
        .lines()
        .find_map(|l| l.strip_prefix(prefix))
        .unwrap_or_else(|| panic!("missing {prefix}"))
}

fn inference(output: &str, prefix: &str) -> [f64; 5] {
    let (se, rest) = line(output, prefix).split_once(" CI95 (").unwrap();
    let (left, rest) = rest.split_once(", ").unwrap();
    let (right, rest) = rest.split_once(") statistic ").unwrap();
    let (stat, prob) = rest.split_once(" p ").unwrap();
    [se, left, right, stat, prob].map(|s| s.parse().unwrap())
}

#[test]
fn ordinary_report_uses_the_original_intercept_and_final_weights() {
    with_fit(VARIABLE, |script| {
        let report = run(script, TRAIN, TEST, &[REPORT]);
        assert!(report.starts_with(&fit(script, TRAIN, TEST).unwrap()));
        assert_eq!(report, run(script, TRAIN, TEST, &["--reread", REPORT]));
        assert!(report.contains("linear t df 13\n"));
        // X'X = 16 I, SSE = 16. The first predictor values are both -1,
        // so the variance at the training origin would be three times larger.
        let se = 1.0 / 13f64.sqrt();
        for (prefix, estimate, prob) in [
            ("linear[0] SE ", 2., 6.8356589275022925e-6),
            ("linear[1] SE ", 3., 7.183502960259559e-8),
            ("linear[2] SE ", -1., 0.003197730308242438),
        ] {
            let [s, lower, upper, t, p] = inference(&report, prefix);
            near(s, se);
            near(lower, estimate - 2.1603686564610127 * se);
            near(upper, estimate + 2.1603686564610127 * se);
            near(t, estimate / se);
            near(p / prob, 1.);
        }
        // Every observation has variance 3/16 at the optimum.
        let [s, lower, upper, z, p] = inference(&report, "logistic[1] SE ");
        near(s, 1. / 3f64.sqrt());
        near(lower, 3f64.ln() - 1.959963984540054 * s);
        near(upper, 3f64.ln() + 1.959963984540054 * s);
        near(z, 3f64.ln() * 3f64.sqrt());
        near(p, 0.0570598203643371);
        near(inference(&report, "logistic[0] SE ")[4], 1.);
        // Changing held-out responses must not change either inference table.
        let changed = run(script, TRAIN, "0,1,123,0", &[REPORT]);
        let tables = |out: &str| {
            out.lines()
                .filter(|l| l.contains("] SE "))
                .collect::<String>()
        };
        assert_eq!(tables(&report), tables(&changed));
    });
}

#[test]
fn threshold_counts_calibration_and_empty_denominators() {
    with_fit(VARIABLE, |script| {
        let out = run(script, TRAIN, TEST, &[REPORT]);
        assert_eq!(line(&out, "accuracy "), "0.75");
        assert_eq!(line(&out, "precision "), "0.75 recall 0.75");
        near(value(line(&out, "Brier "), ""), 0.1875);
        let bounds = line(&out, "accuracy Hoeffding95 independent rows (");
        let (lower, upper) = bounds.split_once(", ").unwrap();
        near(lower.parse().unwrap(), 0.75 - 1.36 / 8f64.sqrt());
        assert_eq!(upper, "1.0)");
        for (bin, expected) in [(2, 0.25), (7, 0.75)] {
            let row = line(&out, &format!("calibration bin {bin} n 4 predicted "));
            let (predicted, observed) = row.split_once(" observed ").unwrap();
            near(predicted.parse().unwrap(), expected);
            near(observed.parse().unwrap(), expected);
        }
        assert_eq!(out.lines().filter(|l| l.starts_with("PR ")).count(), 101);
        assert_eq!(
            line(&out, "PR threshold_pct 50 "),
            "selected 4 TP 3 precision 0.75 recall 0.75"
        );
        assert_eq!(
            line(&out, "PR threshold_pct 0 "),
            "selected 8 TP 4 precision 0.5 recall 1.0"
        );
        let extreme = run(script, TRAIN, "-1000,0,1,0\n1000,0,1,0", &[REPORT]);
        assert_eq!(
            line(&extreme, "PR threshold_pct 100 "),
            "selected 1 TP 0 precision 0.0 recall NA"
        );
        assert!(extreme.contains("calibration bin 9 n 1 predicted 1.0 observed 0.0"));
        let none = run(script, TRAIN, "-1,0,1,1", &[REPORT]);
        assert!(none.contains("precision NA recall 0.0\n"));
    });
}

#[test]
fn df_one_uses_student_t_and_zero_residual_has_no_test() {
    with_fit(VARIABLE, |script| {
        let train = "0,0\n2,1";
        let out = run(script, train, train, &[REPORT]);
        let [se, lower, upper, t, p] = inference(&out, "linear[0] SE ");
        near(se, 1.);
        near(lower, 1. - 12.706204736174705);
        near(upper, 1. + 12.706204736174705);
        near(t, 1.);
        near(p, 0.5);
        let constant = run(script, "1,0\n1,1", train, &[REPORT]);
        assert!(constant.contains("linear inference NA (negligible residual)"));
        assert!(!constant.contains("linear[0] SE"));
    });
}

#[test]
fn firth_handles_complete_separation_without_claiming_ordinary_wald_tests() {
    with_fit(VARIABLE, |script| {
        // Each group has one observation. The adjusted odds are 1/3 and 3.
        let rows = "0,1,0\n1,2,1";
        let out = run(script, rows, rows, &["--firth", REPORT]);
        assert_eq!(
            out,
            run(script, rows, rows, &[REPORT, "--reread", "--firth"])
        );
        let estimates = line(&out, "logistic [").strip_suffix(']').unwrap();
        let (a, b) = estimates.split_once(", ").unwrap();
        near(a.parse().unwrap(), -3f64.ln());
        near(b.parse().unwrap(), 2. * 3f64.ln());
        assert!(out.contains("linear inference NA (no residual degrees of freedom)"));
        assert!(out.contains("logistic method Firth"));
        assert!(out.contains("logistic inference NA (Firth)"));
        assert!(!out.contains("logistic[0] SE"));
    });
}

#[test]
fn report_counts_only_admitted_rows_and_excludes_grouped_accuracy_bound() {
    with_fit(VARIABLE, |script| {
        let data = include_bytes!("../../../../examples/fit-groups.csv");
        let out = run_files_with_options(
            script,
            &[data],
            &["--group-split"],
            &[REPORT, "--drop-missing"],
        )
        .unwrap();
        assert!(out.contains("linear t df 13\n"));
        assert!(out.contains("accuracy bound NA (grouped rows)"));
        assert!(!out.contains("Hoeffding95"));
        near(inference(&out, "linear[0] SE ")[0], 1.0 / 13f64.sqrt());
    });
}

#[test]
fn penalized_profile_keeps_the_full_determinant_and_uses_original_coordinates() {
    with_fit(VARIABLE, |script| {
        let data = "0,1,0\n1,2,1";
        let out = run(script, data, data, &["--profile"]);
        assert_eq!(
            out,
            run(script, data, data, &["--reread", "--profile", "--firth"])
        );
        assert!(out.contains("logistic Firth penalized profile"));
        assert!(!out.contains("logistic inference NA"));
        // Saturated two-group design: after adding Jeffreys' penalty,
        // the group with a success has log likelihood 1.5 log p + .5 log(1-p).
        let ll = |z: f64| 1.5 * z - 2.0 * z.exp().ln_1p();
        let best = ll(3f64.ln());
        for (j, expected_p) in [(0, 0.46945939562162), (1, 0.306315405502736)] {
            let fields = line(&out, &format!("logistic[{j}] profile CI95 ("));
            let (bounds, rest) = fields.split_once(") LR ").unwrap();
            let (lr, prob) = rest.split_once(" p ").unwrap();
            // Fix the intercept to control one group, or fix the slope
            // to constrain both groups symmetrically around zero.
            let ratio = |v: f64| {
                if j == 0 {
                    2.0 * (best - ll(-v))
                } else {
                    4.0 * (best - ll(v / 2.0))
                }
            };
            near(lr.parse().unwrap(), ratio(0.0));
            near(prob.parse().unwrap(), expected_p);
            let (left, right) = bounds.split_once(", ").unwrap();
            for endpoint in [left, right] {
                let delta = ratio(endpoint.parse().unwrap()) - 3.841458820694124;
                assert!(delta.abs() < 2e-10, "{fields}");
            }
        }
        // Move the first observation off x=0. The slope profile stays
        // identical, while the contrast for the original intercept changes.
        let shifted = "2,1,0\n3,2,1";
        let moved = run(script, shifted, shifted, &["--profile"]);
        assert_eq!(line(&moved, "logistic[1] "), line(&out, "logistic[1] "));
        assert_ne!(line(&moved, "logistic[0] "), line(&out, "logistic[0] "));
    });
}

#[test]
fn cluster_scores_count_independent_ids_even_when_the_initial_slots_collide() {
    with_fit(VARIABLE, |script| {
        let grouped = |data: &str, opts: &[&str]| {
            run_files_with_options(script, &[data.as_bytes()], &["--group-split"], opts)
        };
        // P002 and P010 both start in slot 9 of 17. The first rows of
        // P001 and P004 are omitted and only P004 has an evaluation row.
        let data = "P001,NA,1\nP002,0,0\nP010,2,1\nP004,NA,0\n P002 ,1,0\nP004,2,0\nP010,3,1";
        let out = grouped(data, &["--drop-missing", "--cluster"]).unwrap();
        assert_eq!(
            out,
            grouped(data, &["--cluster", "--reread", "--drop-missing"]).unwrap()
        );
        assert!(out.contains("clusters 2 train rows 4\ncluster CR1S t df 1"));
        assert!(out.contains("omitted train rows 1\nomitted test rows 1"));
        // Scores (-2, 2) and (-1, 1), information 4 and 1, correction 2.
        let [se, _, _, t, prob] = inference(&out, "linear[0] SE ");
        near(se, 1.);
        near(t, 1.5);
        near(prob, 1.0 - 2.0 * 1.5f64.atan() / std::f64::consts::PI);
        let [se, _, _, t, prob] = inference(&out, "logistic[0] SE ");
        near(se, 2.);
        near(t, 0.);
        near(prob, 1.);
        let one = grouped("P001,1,1\nP004,0,0\nP001,0,0", &["--cluster"]).unwrap();
        assert!(one.contains("cluster inference NA"));
        assert!(!one.contains("] SE "));
        let flat = grouped(
            include_str!("../../../../examples/fit-groups.csv"),
            &["--drop-missing", "--cluster"],
        )
        .unwrap();
        assert!(flat.contains("linear[1] SE NA (negligible cluster variation)"));
        for option in ["--profile", "--firth"] {
            assert!(matches!(
                grouped(data, &["--cluster", option]),
                Err(RunError::Abort(s)) if s.as_ref() == "--cluster requires ordinary logistic fitting"
            ));
        }
        assert!(matches!(
            run_files_with_options(
                script,
                &[TRAIN.as_bytes(), TEST.as_bytes()],
                &[],
                &["--cluster"]
            ),
            Err(RunError::Abort(s)) if s.as_ref() == "--cluster requires --group-split"
        ));
    });
}
