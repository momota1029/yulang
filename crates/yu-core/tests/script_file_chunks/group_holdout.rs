//! The same group may recur far from its first row. The expected side
//! is independent of record order, response, and missingness.
use super::super::native::run_files_with_options;
use super::{RunError, Script, TEST, TRAIN, VARIABLE, fit, with_fit};

const GROUPED: &str = include_str!("../../../../examples/fit-groups.csv");
const OMIT: &str = "--drop-missing";

fn grouped(script: &Script, rows: &str, options: &[&str]) -> Result<String, RunError> {
    run_files_with_options(script, &[rows.as_bytes()], &["--group-split"], options)
}

fn abort(result: Result<String, RunError>, expected: &str) {
    assert!(
        matches!(&result, Err(RunError::Abort(s)) if s.as_ref()==expected),
        "{result:?} expected {expected}"
    );
}

#[test]
fn grouped_rows_keep_the_original_fit_and_count_omissions_only_once() {
    with_fit(VARIABLE, |script| {
        let original = fit(script, TRAIN, TEST).unwrap();
        let expected =
            format!("{original}train rows 16\nomitted train rows 1\nomitted test rows 1\n");
        abort(grouped(script, GROUPED, &[]), "missing numeric field");
        for opts in [vec![OMIT], vec![OMIT, "--reread"], vec!["--reread", OMIT]] {
            assert_eq!(grouped(script, GROUPED, &opts).unwrap(), expected);
        }
        // An observation spanning the first read block must not change the key.
        let padded = GROUPED.replace("P004,", &format!("{}P004 ,", " ".repeat(65536)));
        assert_eq!(
            grouped(
                script,
                padded.trim_end().replace('\n', "\r\n").as_str(),
                &[OMIT]
            )
            .unwrap(),
            expected
        );
    });
}

#[test]
fn repeated_text_keys_are_independent_of_order_and_eval_values() {
    with_fit(VARIABLE, |script| {
        let base = fit(script, TRAIN, TEST).unwrap();
        let train = TRAIN
            .lines()
            .enumerate()
            .map(|(i, row)| {
                let key = if i % 2 == 0 { "1" } else { "患者A" };
                format!("{key},{row}\n")
            })
            .collect::<String>();
        let test = TEST
            .lines()
            .enumerate()
            .map(|(i, row)| {
                let key = if i % 2 == 0 { "01" } else { "患者B" };
                format!("{key},{row}\n")
            })
            .collect::<String>();
        for data in [format!("{train}{test}"), format!("{test}{train}")] {
            assert_eq!(
                grouped(script, &data, &[]).unwrap(),
                format!("{base}train rows 16\n")
            );
        }
        let more = grouped(script, &format!("{test}{train}患者B,1e9,10,42,0"), &[]).unwrap();
        assert!(more.lines().take(3).eq(base.lines().take(3)));
        assert!(more.contains("test rows 9\n"));
        abort(grouped(script, &train, &[]), "empty evaluation file");
        abort(grouped(script, &test, &[]), "empty training file");
    });
}

#[test]
fn missing_rows_do_not_hide_invalid_ids_widths_numbers_or_labels() {
    with_fit(VARIABLE, |script| {
        for (row, why) in [
            (",0,0", "missing group ID"),
            (" NA ,0,1", "missing group ID"),
            ("P001", "expected group ID and fields"),
            ("P001,NA,2", "expected label 0 or 1"),
            ("P001,bad,NA,1", "expected decimal"),
            ("P001,1e,NA", "expected decimal"),
            ("P001,NA,0\nP001,1,2,0", "inconsistent number of fields"),
            ("P001,NA,0\nP001,1,NA", "no training rows after omitting 2"),
            (
                "P001,1,0\nP001,1,1\nP004,,0",
                "no evaluation rows after omitting 1",
            ),
            (
                "P001,1,0\nP001,1,1\nP004,,1,0",
                "inconsistent number of fields",
            ),
        ] {
            abort(grouped(script, row, &[OMIT]), why);
        }
    });
}

#[test]
fn separate_inputs_default_to_strict_and_can_drop_rows_explicitly() {
    with_fit(VARIABLE, |script| {
        let train = format!("NA,1,1,0\n1,2, ,1\n{TRAIN}1,1,1,NA\n");
        let test = format!("{TEST} ,1, ,NA\n");
        abort(fit(script, &train, TEST), "missing numeric field");
        abort(fit(script, TRAIN, "1,1,1,NA"), "missing label");
        abort(fit(script, TRAIN, "1,1,1,1e0"), "expected decimal");
        let base = fit(script, TRAIN, TEST).unwrap();
        for opts in [vec![OMIT], vec![OMIT, "--reread"]] {
            let actual =
                run_files_with_options(script, &[train.as_bytes(), test.as_bytes()], &[], &opts)
                    .unwrap();
            assert_eq!(
                actual,
                format!("{base}omitted train rows 3\nomitted test rows 1\n")
            );
        }
    });
}
