use super::{RunError, execute, roots};

#[test]
fn csv_decodes_once_with_exact_identifiers_and_typed_missing_cells() {
    let source = r#"use std::stats::dataframe::*
use std::stats::frame::*
my csv = format_delimited "," [["id","city","enabled","x"],["9007199254740993","川,海","FALSE","-0.0"],["-12.0","a\nb","1","NA"],["NA","","","3e2"]]
my f = delimited_frame "," [int_type,str_type,bool_type,float_type] csv
(f.nrows, f.ncols, f.names)
f.schema == [int_type,str_type,bool_type,float_type]
(f.ints 0).options
(f.strings 1).options
(f.bools 2).options
(f.floats 3).options
(f.floats 3).filled 4.0
(f.bools 2).missing_count
(f.ints 0).observed
(f.ints 0).at 2
f.complete_mask [0,3]
(f.ints 0).present"#;
    assert_eq!(
        roots(source),
        [
            r#"(3, 4, ["id", "city", "enabled", "x"])"#,
            "true",
            "[opt::just 9007199254740993, opt::just -12, opt::nil]",
            r#"[opt::just "川,海", opt::just "a\nb", opt::nil]"#,
            "[opt::just false, opt::just true, opt::nil]",
            "[opt::just -0.0, opt::nil, opt::just 300.0]",
            "[-0.0, 4.0, 300.0]",
            "1",
            "[9007199254740993, -12]",
            "opt::nil",
            "[true, false, false]",
            "[true, true, false]",
        ]
    );
}

#[test]
fn row_and_column_operations_preserve_types_masks_and_the_source() {
    let source = r#"use std::stats::dataframe::*
my t = dataframe [masked_int_column "id" [2,99,1] [true,false,true],str_column "s" ["NA","","b"],masked_bool_column "ok" [false,true,true] [true,false,true]]
my h = t.take_rows [1,0,2,1]
my u = (h.select_columns_at [1,0]).rename_column 1 "key"
my v = u.with_column: float_column "score" [4.0,2.0,3.0,1.0]
my w = v.with_column: bool_column "s" [true,false,true,false]
my keep = (w.filter_rows [true,true,false,true]).drop_missing [1]
(u.names,v.names,w.names)
(h.ints 0).options
(h.strings 1).options
(keep.bools 0).required
(keep.floats 2).required
(h.bind_rows (t.select_columns_at [2,1,0])).nrows
((h.bind_rows (t.select_columns_at [2,1,0])).bools 2).options
((t.select_columns_at [1]).bind_columns (t.select_columns_at [2])).names
(t.ints 0).present
my z = delimited_frame "," [float_type,bool_type] "p,q"
(z.nrows,(z.floats 0).options,(z.bools 1).required)
(z.filter_rows []).schema == [float_type,bool_type]
(t.take_rows []).schema == t.schema"#;
    assert_eq!(
        roots(source),
        [
            r#"(["s", "key"], ["s", "key", "score"], ["s", "key", "score"])"#,
            "[opt::nil, opt::just 2, opt::just 1, opt::nil]",
            r#"[opt::just "", opt::just "NA", opt::just "b", opt::just ""]"#,
            "[false]",
            "[2.0]",
            "7",
            "[opt::nil, opt::just false, opt::just true, opt::nil, opt::just false, opt::nil, opt::just true]",
            r#"["s", "ok"]"#,
            "[true, false, true]",
            "(0, [], [])",
            "true",
            "true",
        ]
    );
}

fn aborts(prefix: &str, cases: &[(&str, &str)]) {
    for (code, reason) in cases {
        let source = format!("use std::stats::dataframe::*\n{prefix}\n{code}");
        let result = execute(&source, &mut Vec::new());
        assert!(
            matches!(&result, Err(RunError::Abort(m)) if m.contains(reason)),
            "{source}\nexpected {reason}, got {result:?}"
        );
    }
}

#[test]
fn invalid_schema_cell_or_operation_fails_at_the_boundary() {
    aborts(
        r#"my d = dataframe [int_column "i" [1], masked_bool_column "b" [false] [false]]"#,
        &[
            (r#"dataframe []"#, "missing column names"),
            (
                r#"dataframe [int_column "i" [1],str_column "s" []]"#,
                "unequal column lengths",
            ),
            (r#"masked_int_column "i" [1] []"#, "unequal column lengths"),
            (
                r#"typed_frame [int_type] [["i","s"]]"#,
                "unequal column lengths",
            ),
            (
                r#"typed_frame [column_kind {code:7}] [["i"]]"#,
                "invalid column type",
            ),
            (
                r#"typed_frame [int_type] [["i"],["9007199254740992.1"]]"#,
                "noninteger",
            ),
            (
                r#"typed_frame [str_type,bool_type] [["s","b"],["NA","maybe"]]"#,
                "invalid boolean in b at row 1",
            ),
            (r#"d.rename_column 0 "b""#, "duplicate column"),
            (
                r#"d.with_column (int_column "j" [])"#,
                "unequal column lengths",
            ),
            (
                r#"d.bind_rows (dataframe [float_column "i" [1.0],bool_column "b" [true]])"#,
                "column types differ",
            ),
            ("d.floats 0", "wrong type for column"),
            ("(d.bools 1).required", "missing value"),
            ("d.take_rows [-1]", "row index"),
            ("d.filter_rows []", "mask length"),
            ("d.select_columns_at [0,0]", "repeated column"),
            ("d.complete_mask [2]", "column index"),
        ],
    );
}

#[test]
fn series_keep_their_static_type_and_callbacks_do_not_visit_missing_cells() {
    let source = r#"use std::stats::dataframe::*
my d = dataframe [masked_int_column "id" [1,-44,2] [true,false,true],masked_str_column "s" ["b","c",""] [true,false,true]]
my ids:int_series = d.ints 0
my tags:str_series = d.strings 1
my req:array int = ids.filled 0
my score x = if x < 0: builtin::abort "hidden payload" else: 2*x
my doubled:int_series = ids.map_present score
my mask:array bool = ids.matching: \x -> score x > 2
my fresh = d.with_column: doubled.as_column "y"
(ids.options,tags.observed,req)
((fresh.filter_rows mask).ints 0).required
(fresh.ints 2).options
(d.ints 0).options
(tags.map_present (\s -> s+"!")).options"#;
    assert_eq!(
        roots(source),
        [
            r#"([opt::just 1, opt::nil, opt::just 2], ["b", ""], [1, 0, 2])"#,
            "[2]",
            "[opt::just 2, opt::nil, opt::just 4]",
            "[opt::just 1, opt::nil, opt::just 2]",
            r#"[opt::just "b!", opt::nil, opt::just "!"]"#,
        ]
    );
}

#[test]
fn a_replacement_must_have_the_element_type_even_if_no_cells_are_missing() {
    use yu_core::effect::nominal::syntax::Cause;
    let lib = super::Prelude::standard().unwrap();
    let source = r#"use std::stats::dataframe::*
my ids:int_series = (dataframe [int_column "id" [1,2]]).ints 0
ids.filled "oops""#;
    let issue = lib.compile_script(source.into()).err().unwrap();
    assert_eq!(issue.cause, Cause::InconsistentTypes);
}

#[test]
fn options_round_trip_including_all_nil_empty_and_literal_na() {
    let source = r#"use std::stats::dataframe::*
my i = opt_int_column "id" [nil,just 0,just 9007199254740993]
my f = opt_float_column "price" [just 0.0,nil,just 3.5]
my b = opt_bool_column "b" [nil,nil,nil]
my s = opt_str_column "s" [just "",just "NA",nil]
my d = dataframe [i,f,b,s]
(d.ints 0).options
(d.floats 1).options
(d.bools 2).options
(d.strings 3).options
(dataframe [opt_int_column "id" []]).nrows"#;
    assert_eq!(
        roots(source),
        [
            "[opt::nil, opt::just 0, opt::just 9007199254740993]",
            "[opt::just 0.0, opt::nil, opt::just 3.5]",
            "[opt::nil, opt::nil, opt::nil]",
            r#"[opt::just "", opt::just "NA", opt::nil]"#,
            "0",
        ]
    );
}
