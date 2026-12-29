use super::{RunError, close, execute, roots};

#[path = "dataframe/examples.rs"]
mod examples;
#[path = "dataframe/export.rs"]
mod export;
#[path = "dataframe/gaps.rs"]
mod gaps;
#[path = "dataframe/missing.rs"]
mod missing;
#[path = "dataframe/offsets.rs"]
mod offsets;
#[path = "dataframe/reshape.rs"]
mod reshape;
#[path = "dataframe/responses.rs"]
mod responses;
#[path = "dataframe/runs.rs"]
mod runs;
#[path = "dataframe/scans.rs"]
mod scans;
#[path = "dataframe/series.rs"]
mod series;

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

#[test]
fn composite_codes_keep_encounter_order_and_sort_stably_with_nulls_last() {
    let source = r#"use std::stats::dataframe::*
use std::stats::frame_groups::*
my d = dataframe [masked_int_column "i" [1,1,-2,7,0,1] [true,true,true,false,false,true],str_column "s" ["b","a","b","a","a","a"],float_column "x" [5.0,2.0,3.0,0.0,-0.0,2.0],bool_column "flag" [true,false,true,true,true,false]]
my g = d.grouped [0,1]
g.codes
g.first
g.indices
g.sizes
(g.keys.ints 0).options
(g.keys.strings 1).required
g.counts 0
(g.broadcast (int_column "n" g.sizes)).int_data
d.order_by [ascending 0,descending 1]
d.order_by [descending 2,ascending 3]
((d.arrange [descending 0,ascending 1]).strings 1).required
(d.grouped [2,3]).codes
((d.distinct_on [0,1]).floats 2).required
(d.take_rows []).order_by [ascending 1]
((d.take_rows []).grouped [0,1]).indices"#;
    assert_eq!(
        roots(source),
        [
            "[0, 1, 2, 3, 3, 1]",
            "[0, 1, 2, 3]",
            "[[0], [1, 5], [2], [3, 4]]",
            "[1, 2, 1, 2]",
            "[opt::just 1, opt::just 1, opt::just -2, opt::nil]",
            r#"["b", "a", "b", "a"]"#,
            "[1, 2, 1, 0]",
            "[1, 2, 1, 2, 2, 2]",
            "[2, 0, 1, 5, 3, 4]",
            "[0, 2, 1, 5, 3, 4]",
            r#"["a", "a", "b", "b", "a", "a"]"#,
            "[0, 1, 2, 3, 3, 1]",
            "[5.0, 2.0, 3.0, 0.0]",
            "[]",
            "[]",
        ]
    );
}

#[test]
fn group_statistics_preserve_integer_totals_and_skip_empty_samples() {
    let source = r#"use std::stats::dataframe::*
use std::stats::frame_groups::*
use std::stats::order::*
my d = dataframe [str_column "label" ["x","z","x","y","y","z","z"],opt_int_column "id" [just 9007199254740993,nil,just 9007199254740994,just 0,nil,nil,nil],opt_float_column "v" [just 1.0,just 1.0,just 3.0,nil,nil,just 2.0,just 3.0]]
my g = d.grouped [0]
my a = g.summary 1
a.names
(a.ints 1).options
(a.ints 2).options
(a.ints 3).options
(a.floats 4).options
my dev = a.floats 5
(dev.present,dev.values[0] > 0.70,dev.values[0] < 0.71)
(a.ints 6).options
(a.ints 7).options
my b = g.summary 2
(b.floats 3).options
(b.floats 5).at 1
my val = g.reduce "med" 2 median
((g.keys.with_column val).floats 1).options
((d.with_column (g.broadcast val)).floats 3).options
my empty = ((d.take_rows []).grouped [0]).summary 1
empty.nrows
empty.schema == a.schema"#;
    assert_eq!(
        roots(source),
        [
            r#"["label", "n", "missing", "sum", "mean", "sd", "min", "max"]"#,
            "[opt::just 2, opt::just 0, opt::just 1]",
            "[opt::just 0, opt::just 3, opt::just 1]",
            "[opt::just 18014398509481987, opt::nil, opt::just 0]",
            "[opt::just 9007199254740994.0, opt::nil, opt::just 0.0]",
            "([true, false, false], true, true)",
            "[opt::just 9007199254740993, opt::nil, opt::just 0]",
            "[opt::just 9007199254740994, opt::nil, opt::just 0]",
            "[opt::just 4.0, opt::just 6.0, opt::nil]",
            "opt::just 1.0",
            "[opt::just 2.0, opt::just 2.0, opt::nil]",
            "[opt::just 2.0, opt::just 2.0, opt::just 2.0, opt::nil, opt::nil, opt::just 2.0, opt::just 2.0]",
            "0",
            "true",
        ]
    );
}

#[test]
fn composite_join_multiplies_duplicates_excludes_nulls_and_coalesces_right_keys() {
    let source = r#"use std::stats::dataframe::*
use std::stats::frame_join::*
my a = dataframe [int_column "row" [0,1,2,3,4],opt_int_column "k" [just 9007199254740993,just 2,nil,just 9007199254740993,just 2],str_column "txt" ["a","b","a","a","c"]]
my b = dataframe [str_column "key" ["a","a","b","a","a","x"],int_column "val" [0,1,2,3,4,5],opt_int_column "q" [just 9007199254740992,just 9007199254740993,just 2,just 9007199254740993,nil,just 3]]
my z = a.join_full [1,2] [2,0] b
z.names
(z.ints 0).options
(z.ints 1).options
(z.strings 2).required
(z.ints 3).options
(a.join_inner [1,2] [2,0] b).nrows
(a.join_left [1,2] [2,0] b).nrows
((a.join_semi [1,2] [2,0] b).ints 0).options
((a.join_anti [1,2] [2,0] b).ints 0).options
(((a.take_rows []).join_full [1,2] [2,0] b).ints 1).options
((a.join_left [1,2] [2,0] (b.take_rows [])).ints 3).options
((a.take_rows []).join_inner [1,2] [2,0] (b.take_rows [])).nrows
(a.join_inner [1,2] [1,0] (b.select_columns_at [0,2])).names"#;
    assert_eq!(
        roots(source),
        [
            r#"["row", "k", "txt", "val"]"#,
            "[opt::just 0, opt::just 0, opt::just 1, opt::just 2, opt::just 3, opt::just 3, opt::just 4, opt::nil, opt::nil, opt::nil]",
            "[opt::just 9007199254740993, opt::just 9007199254740993, opt::just 2, opt::nil, opt::just 9007199254740993, opt::just 9007199254740993, opt::just 2, opt::just 9007199254740992, opt::nil, opt::just 3]",
            r#"["a", "a", "b", "a", "a", "a", "c", "a", "a", "x"]"#,
            "[opt::just 1, opt::just 3, opt::just 2, opt::nil, opt::just 1, opt::just 3, opt::nil, opt::just 0, opt::just 4, opt::just 5]",
            "5",
            "7",
            "[opt::just 0, opt::just 1, opt::just 3]",
            "[opt::just 2, opt::just 4]",
            "[opt::just 9007199254740992, opt::just 9007199254740993, opt::just 2, opt::just 9007199254740993, opt::nil, opt::just 3]",
            "[opt::nil, opt::nil, opt::nil, opt::nil, opt::nil]",
            "0",
            r#"["row", "k", "txt"]"#,
        ]
    );
}

#[test]
fn reject_ambiguous_keys_columns_and_misaligned_summaries() {
    aborts(
        r#"use std::stats::frame_groups::*
use std::stats::frame_join::*
my a = dataframe [int_column "id" [1,2],str_column "label" ["a","b"]]
my b = dataframe [int_column "id" [1,2],float_column "value" [1.0,2.0]]"#,
        &[
            ("a.grouped []", "at least one column"),
            ("a.arrange [ascending 0,descending 0]", "repeated column"),
            ("(a.grouped [0]).summary 1", "expected a numeric column"),
            (
                r#"(a.grouped [0]).broadcast (bool_column "x" [true])"#,
                "unequal group count",
            ),
            ("a.join_left [0] [0,1] b", "different widths"),
            ("a.join_inner [0] [1] b", "column types differ"),
            ("a.join_full [0] [0] a", "duplicate column"),
            ("a.join_anti [0,1] [1,1] b", "repeated column"),
            ("a.join_semi [0] [2] b", "column index"),
        ],
    );
}

#[test]
fn typed_model_uses_complete_training_rows_and_restores_predictions_in_test_order() {
    let source = r#"use std::stats::dataframe::*
use std::stats::frame_model::*
use std::stats::model::*
use std::stats::prediction::*
use std::stats::design::*
my t = delimited_frame "," [int_type,float_type,str_type] "y,x,group\n3,0,A\n1,0,B\n5,1,A\n4,1,B\n7,2,A\n7,2,B\n9,3,A\n10,3,B\n15,NA,A\nNA,2,C"
my s = (t.model_sample 0 [1] [2]).interact 1 2
my fit = s.fit lm
my test = delimited_frame "," [str_type,int_type] "group,x\nA,4\nNA,2\nB,1\nA,NA"
my pred = test.predict_using (as_predictor fit) s.design
my output = test.with_column: test.prediction_column "fit" (as_predictor fit) s.design
s.total
s.indices[7]
builtin::length s.design.levels[0]
s.design.width
s.design.products[0][1]
fit.coefficients[0]
fit.coefficients[1]
fit.coefficients[2]
fit.coefficients[3]
pred.indices[1]
pred.values[0]
pred.values[1]
(output.floats 2).missing_count
(output.floats 2).values[2]
(test.design_for s.design).rows[1][2]
builtin::length (t.model_sample 0 [] []).indices
builtin::length (test.design_for (t.model_sample 0 [] []).design).indices
(t.model_contrasts (\j k -> sum_contrasts k) 0 [1] [2]).rows[0][1]
builtin::length ((test.take_rows []).design_for s.design).indices"#;
    // A has y=3+2x. B has y=1+3x, so the interaction is one.
    close(
        source,
        &[
            10., 7., 2., 3., 1., 3., 2., -2., 1., 2., 11., 4., 2., 4., 1., 9., 4., 1., 0.,
        ],
    );
}

#[test]
fn in_memory_factor_labels_do_not_go_through_text_missing_rules() {
    let source = r#"use std::stats::dataframe::*
use std::stats::frame_model::*
my y = opt_float_column "y" [just 1.0,just 0.0,nil,just 2.0]
my labels = str_column "region" ["NA","","holdout",""]
my d = dataframe [y,labels]
my sample = frame_sample 0 [] [1] d
sample.indices
sample.design.levels
sample.rows
my new_data = dataframe [opt_str_column "region" [just "",nil,just "NA"]]
(frame_design_rows sample.design new_data).indices
(frame_design_rows sample.design new_data).rows"#;
    assert_eq!(
        roots(source),
        [
            "[0, 1, 3]",
            r#"[["NA", ""]]"#,
            "[[0.0], [1.0], [1.0]]",
            "[0, 2]",
            "[[1.0], [0.0]]",
        ]
    );
}

#[test]
fn model_errors_do_not_silently_relearn_columns_or_factor_levels() {
    aborts(
        r#"use std::stats::frame_model::*
my train = delimited_frame "," [float_type,int_type,str_type] "y,x,site\n1,0,A\n2,1,B\nNA,2,C"
my s = train.model_sample 0 [1] [2]"#,
        &[
            ("train.model_sample 0 [0] []", "repeated column"),
            ("train.model_sample 0 [2] []", "expected a numeric column"),
            ("train.model_sample 0 [] [1]", "wrong type for column"),
            (
                "(train.take_rows [2]).model_sample 0 [1] [2]",
                "no complete model rows",
            ),
            (
                "(train.select_columns_at [1]).design_for s.design",
                "unknown column site",
            ),
            ("train.design_for s.design", "unknown factor level C"),
            (
                r#"(typed_frame [int_type,int_type] [["y","x"],["1","1e400"]]).model_sample 0 [1] []"#,
                "nonfinite conversion in x at row 1",
            ),
        ],
    );
}

#[test]
fn heavily_colliding_buckets_still_assign_dense_codes_in_input_order() {
    // At n=96 all multiples of 193 start at slot 0. At n=128 the
    // 257-based string hash sees only the last byte modulo 257.
    let source = r#"use std::stats::dataframe::*
use std::stats::frame_groups::*
use std::stats::frame_join::*
my xs = (0..<96).map: \i -> (builtin::int_mod(i,32)-16)*193
my live = (0..<96).map: \i -> not (builtin::int_mod(i,19) == 0)
my d = dataframe [masked_int_column "idx" xs live]
my index = d.grouped [0]
index.sizes[0]
index.first[32]
(d.distinct_on [0]).nrows
index.indices[1]
index.indices[0]
my a = (0..<128).map: \i -> "v%{builtin::int_mod(i,64)}x"
my b = dataframe [str_column "code" a]
(b.grouped [0]).keys.nrows
(b.grouped [0]).indices[12]
(b.join_inner [0] [0] b).nrows"#;
    assert_eq!(
        roots(source),
        [
            "6",
            "51",
            "33",
            "[1, 33, 65]",
            "[0, 19, 38, 57, 76, 95]",
            "64",
            "[12, 76]",
            "256",
        ]
    );
}
