use super::{RunError, close, execute, roots};

#[test]
fn many_to_many_joins_follow_both_input_orders() {
    let source = r#"use std::stats::frame::*
my left = [["i","id"],["a","y"],["b","x"],["c","y"],["d","k"]]
my right = [["id","v"],["x","1"],["y","2"],["y","3"],["z","4"]]
match_keys ["x","y","y"] ["y","k","x"]
full_join "id" left right
semi_join "id" left right
anti_join "id" left right"#;
    assert_eq!(
        roots(source),
        [
            "[1, -1, 0]",
            r#"[["i", "id", "v"], ["a", "y", "2"], ["a", "y", "3"], ["b", "x", "1"], ["c", "y", "2"], ["c", "y", "3"], ["d", "k", ""], ["", "z", "4"]]"#,
            r#"[["i", "id"], ["a", "y"], ["b", "x"], ["c", "y"]]"#,
            r#"[["i", "id"], ["d", "k"]]"#,
        ]
    );
}

#[test]
fn quoted_pivot_and_composite_keys_do_not_lose_empty_cells() {
    let source = r#"use std::stats::frame::*
use std::stats::table::*
my t = [["id","a","b"],["東京"," x ",""],["大阪", "山,川","y"]]
my long = pivot_longer ["id"] "k" "v" t
my parsed = delimited ",": format_delimited "," long
pivot_wider "id" "k" "v" parsed
my pairs = [["a","b"],["x,y","z"],["x","y,z"],["x,y","z"]]
distinct_rows ["a","b"] pairs
bind_rows t [["b","id","a"],["8","神戸","7"]]"#;
    assert_eq!(
        roots(source),
        [
            r#"[["id", "a", "b"], ["東京", " x ", ""], ["大阪", "山,川", "y"]]"#,
            r#"[["a", "b"], ["x,y", "z"], ["x", "y,z"]]"#,
            r#"[["id", "a", "b"], ["東京", " x ", ""], ["大阪", "山,川", "y"], ["神戸", "7", "8"]]"#,
        ]
    );
}

#[test]
fn imputation_reuses_training_names_and_keeps_boundary_gaps() {
    let source = r#"use std::stats::*
use std::stats::table::*
use std::stats::missing::*
my train = [["x","y"],["1","7"],["5","11"],["NA","8"]]
my test = [["y","x"],["2",""],["0","0"],["NA","NA"],["3","20"],["4","NA"]]
my col = numeric_column "x" test
impute_rows(fit_imputer median ["x","y"] train,test)
(complete_rows ["x","y"] test).indices
(forward_fill col).present
(backward_fill col).present
(interpolate_missing col).values
(interpolate_missing col).present
col.present"#;
    assert_eq!(
        roots(source),
        [
            "[[3.0, 2.0], [0.0, 0.0], [3.0, 8.0], [20.0, 3.0], [3.0, 4.0]]",
            "[1, 3]",
            "[false, true, true, true, true]",
            "[true, true, true, true, false]",
            "[0.0, 0.0, 10.0, 20.0, 0.0]",
            "[false, true, true, true, false]",
            "[false, true, false, true, false]",
        ]
    );
}

#[test]
fn holdout_outcomes_do_not_enter_their_own_predictions() {
    close(
        r#"use std::stats::*
use std::stats::validation::*
my rows = [[1.0],[2.0],[3.0],[4.0]]
my average(train, y, test: list (list float)) = test.map: \_ -> mean y
my pred = cross_predict [1,0,1,0] average rows [1,2,99,6]
pred[0]
pred[1]
pred[2]
pred[3]"#,
        &[4.0, 50.0, 4.0, 50.0],
    );
}

#[test]
fn invalid_data_do_not_change_alignment_or_combine_pivot_cells() {
    for (modules, call, reason) in [
        (
            "frame",
            r#"left_join "x" [["x","y"]] [["y","x"]]"#,
            "duplicate column",
        ),
        (
            "frame",
            r#"pivot_wider "x" "k" "v" [["x","k","v"],["a","1",""],["a","1","2"]]"#,
            "duplicate pivot cell",
        ),
        (
            "frame",
            r#"filter_rows [true] [["x"]]"#,
            "unequal column lengths",
        ),
        (
            "missing",
            r#"fit_imputer mean ["x"] [["x"],["NA"]]"#,
            "no observations in x",
        ),
        (
            "validation",
            r#"group_folds 7 3 ["a","b","a"]"#,
            "one group per fold",
        ),
        ("validation", "time_splits 3 2 2 8", "invalid time split"),
        (
            "validation",
            "fold_indices 1 [0,0]",
            "empty training or test fold",
        ),
    ] {
        let source = format!("use std::stats::*\nuse std::stats::{modules}::*\n{call}");
        let result = execute(&source, &mut Vec::new());
        assert!(
            matches!(&result,Err(RunError::Abort(message)) if message.contains(reason)),
            "{source}\n{result:?}"
        );
    }
}

#[test]
fn wide_headers_preserve_first_error_order_even_when_names_share_a_slot() {
    // With 128 names the current factor table has 257 slots. The
    // shared last byte gives all of these distinct keys the same slot.
    let source = r#"use std::stats::table::*
my ids = (0..<128).map: \i -> "観測%{i}q"
my t = delimited "," (builtin::str_join ids ",")
(builtin::length t[0],t[0][0],t[0][127])"#;
    assert_eq!(roots(source), [r#"(128, "観測0q", "観測127q")"#]);
    for (width, start, message) in [
        (16, "x,x,,", "duplicate column name"),
        (17, "x,x,,", "duplicate column name"),
        (17, "x,,x,", "empty column name"),
        (128, "観測124q,y,z,", "duplicate column name"),
    ] {
        let source = format!(
            r#"use std::stats::table::*
my rest = (0..<{count}).map: \i -> "観測%{{i}}q"
delimited "," ("{start}"+builtin::str_join rest ",")"#,
            count = width - 3
        );
        let result = execute(&source, &mut Vec::new());
        assert!(
            matches!(&result, Err(RunError::Abort(m)) if m.contains(message)),
            "{source}\n{result:?}"
        );
    }
}

#[test]
fn apply_the_decimal_sign_after_conversion_to_binary64_including_zero() {
    let source = r#"use std::stats::table::*
my readings = [["x"],["0"],["-0"],["-0.0"],["-0e+18"],["-.0e-18"],["-1e-400"],["1e-400"],["+0"]]
required_column "x" readings
required_integer_column_at 0 [["x"],["-0.0"],["-12.0"],["+3e2"]]"#;
    assert_eq!(
        roots(source),
        [
            "[0.0, -0.0, -0.0, -0.0, -0.0, -0.0, 0.0, 0.0]",
            "[0, -12, 300]"
        ]
    );
}
