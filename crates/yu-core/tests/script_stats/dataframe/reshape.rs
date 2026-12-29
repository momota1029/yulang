use super::{aborts, roots};

#[test]
fn pivots_preserve_identifier_order_and_distinguish_values_from_absence() {
    let source = r#"use std::stats::dataframe::*
use std::stats::frame_reshape::*
my id = opt_int_column "station" [just 9007199254740993,nil,just 3]
my side = str_column "side" ["N","S","N"]
my x = opt_float_column "x" [just 0.0, just 3.0, nil]
my y = opt_float_column "y" [just 1.5, nil, just 7.0]
my d = dataframe [x,id,y,side]
my long = d.longer [3,1] "name" "reading"
my wide = long.wider [0,1] 2 3
long.names
(long.ints 1).options
(long.strings 2).required
(long.floats 3).options
wide.names
(wide.ints 1).options
(wide.floats 2).options
(wide.floats 3).options
my holes = (long.take_rows [1,2,5]).wider [1] 2 3
holes.names
(holes.floats 2).options
my empty = (d.take_rows []).longer [1,3] "name" "reading"
empty.nrows
(empty.wider [0,1] 2 3).names
my s = dataframe [id, str_column "a" ["NA","","q"],str_column "b" ["","x","r"]]
((s.longer [0] "k" "v").strings 2).options"#;
    assert_eq!(
        roots(source),
        [
            r#"["side", "station", "name", "reading"]"#,
            "[opt::just 9007199254740993, opt::just 9007199254740993, opt::nil, opt::nil, opt::just 3, opt::just 3]",
            r#"["x", "y", "x", "y", "x", "y"]"#,
            "[opt::just 0.0, opt::just 1.5, opt::just 3.0, opt::nil, opt::nil, opt::just 7.0]",
            r#"["side", "station", "x", "y"]"#,
            "[opt::just 9007199254740993, opt::nil, opt::just 3]",
            "[opt::just 0.0, opt::just 3.0, opt::nil]",
            "[opt::just 1.5, opt::nil, opt::just 7.0]",
            r#"["station", "y", "x"]"#,
            "[opt::nil, opt::just 3.0, opt::nil]",
            "0",
            r#"["station", "side"]"#,
            r#"[opt::just "NA", opt::just "", opt::just "", opt::just "x", opt::just "q", opt::just "r"]"#,
        ]
    );
}

#[test]
fn boolean_and_integer_measurements_do_not_pass_through_float_or_text() {
    let source = r#"use std::stats::dataframe::*
use std::stats::frame_reshape::*
my id = int_column "id" [1,2]
my flags = dataframe [id, opt_bool_column "x" [just false,nil],bool_column "y" [true,false]]
my ids = dataframe [id, int_column "a" [9007199254740993,0],opt_int_column "b" [nil,just 1]]
my p = flags.longer [0] "key" "value"
(p.bools 2).options
((p.wider [0] 1 2).bools 1).options
((ids.longer [0] "key" "value").ints 2).options"#;
    assert_eq!(
        roots(source),
        [
            "[opt::just false, opt::just true, opt::nil, opt::just false]",
            "[opt::just false, opt::nil]",
            "[opt::just 9007199254740993, opt::nil, opt::just 0, opt::just 1]",
        ]
    );
}

#[test]
fn a_missing_first_measurement_does_not_make_a_second_write_unambiguous() {
    aborts(
        r#"use std::stats::frame_reshape::*
my t = dataframe [int_column "id" [1,1],str_column "k" ["a","a"],opt_int_column "v" [nil,just 3]]"#,
        &[
            ("t.wider [0] 1 2", "duplicate pivot cell"),
            (r#"t.longer [0] "variable" "value""#, "different types"),
            (
                r#"t.longer [0,1,2] "variable" "value""#,
                "no measurement columns",
            ),
            (
                r#"(t.with_column (opt_str_column "k" [nil,just "a"])).wider [0] 1 2"#,
                "missing value",
            ),
            (
                r#"(t.with_column (str_column "k" ["id","x"])).wider [0] 1 2"#,
                "duplicate column name",
            ),
        ],
    );
}
