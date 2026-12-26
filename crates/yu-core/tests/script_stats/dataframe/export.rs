use super::{aborts, roots};

#[test]
fn exporting_and_reading_again_preserves_quoted_cells_and_missing_positions() {
    let source = r#"use std::stats::dataframe::*
use std::stats::methods::*
use std::stats::table::*
my ids = opt_int_column "shop,id" [just 9007199254740993,nil,just (-9),just 0]
my tags = masked_str_column "note" ["川,海"," \u{22}北\u{22} ","a\r\nb","NA"] [true,true,true,false]
my flags = opt_bool_column "ok" [just true,just false,nil,nil]
my xs = opt_float_column "temp" [just (-0.0),nil,just 0.25,just (-3.5)]
my d = dataframe [ids,tags,flags,xs]
my csv = d.format_delimited ","
my result = delimited_frame "," d.schema csv
my raw = d.as_table
csv == raw.format_delimited ","
(delimited "," csv) == raw
result.names
(result.ints 0).options
(result.strings 1).options
(result.bools 2).options
(result.floats 3).options
(typed_frame d.schema raw).as_table == raw
(delimited_frame "\t" d.schema (d.format_delimited "\t")).as_table == raw
(d.take_rows []).as_table
(delimited_frame "," [int_type] ((dataframe [opt_int_column "x" [nil,nil]]).format_delimited ",")).nrows"#;
    assert_eq!(
        roots(source),
        [
            "true",
            "true",
            r#"["shop,id", "note", "ok", "temp"]"#,
            "[opt::just 9007199254740993, opt::nil, opt::just -9, opt::just 0]",
            r#"[opt::just "川,海", opt::just " \"北\" ", opt::just "a\r\nb", opt::nil]"#,
            "[opt::just true, opt::just false, opt::nil, opt::nil]",
            "[opt::just -0.0, opt::nil, opt::just 0.25, opt::just -3.5]",
            "true",
            "true",
            r#"[["shop,id", "note", "ok", "temp"]]"#,
            "2",
        ]
    );
}

#[test]
fn compact_exponents_keep_exact_values_inside_the_decimal_reader_limit() {
    let source = r#"use std::stats::dataframe::*
my schema = [int_type,float_type]
my d = delimited_frame "," schema "k,x\n-11e1024,1e-322\n1e1024,-5e-324\n42,1.0e308\n-4,3.141592653589793\n0,1.0000000000000002\n1,2.2250738585072014e-308"
my out = delimited_frame "," schema (d.format_delimited ",")
(out.ints 0).required == (d.ints 0).required
(out.floats 1).required == (d.floats 1).required
d.as_table[1][1].len < 1024"#;
    assert_eq!(roots(source), ["true", "true", "true"]);
}

#[test]
fn export_does_not_silently_turn_observations_into_missing_or_unreadable_cells() {
    aborts(
        r#"my first = delimited_frame "," [int_type] "x\n1e1024"
my big = (first.ints 0).required[0]+1"#,
        &[
            (
                r#"(dataframe [str_column "label" ["ok","NA"]]).format_delimited ",""#,
                "reserved missing text in label at row 2",
            ),
            (
                r#"(dataframe [str_column "literal" [""]]).as_table"#,
                "reserved missing text in literal at row 1",
            ),
            (
                r#"(dataframe [int_column "id" [big]]).as_table"#,
                "number too long to export in id at row 1",
            ),
            (
                r#"first.format_delimited "||""#,
                "single ASCII field separator",
            ),
        ],
    );
}
