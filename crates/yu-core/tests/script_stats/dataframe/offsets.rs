use super::{aborts, execute, roots};

#[test]
fn distance_counts_positions_including_missing_observations() {
    let source = r#"use std::stats::dataframe::{dataframe, opt_int_column, lag as prior, lead, row_diff, changed}
my d = dataframe [opt_int_column "x" [just 5,nil,just 0,just -3,just 7]]
my x = d.ints 0
(prior 1 x).options
(lead 2 x).options
(row_diff 1 x).options
(changed 2 x).options
(x.lag 1).options == (prior 1 x).options
(x.lead 2).options == (lead 2 x).options
(x.row_diff 1).options == (row_diff 1 x).options
(x.changed 2).options == (changed 2 x).options
x.options"#;
    assert_eq!(
        roots(source),
        [
            "[opt::nil, opt::just 5, opt::nil, opt::just 0, opt::just -3]",
            "[opt::just 0, opt::just -3, opt::just 7, opt::nil, opt::nil]",
            "[opt::nil, opt::nil, opt::nil, opt::just -3, opt::just 10]",
            "[opt::nil, opt::nil, opt::just true, opt::nil, opt::just true]",
            "true",
            "true",
            "true",
            "true",
            "[opt::just 5, opt::nil, opt::just 0, opt::just -3, opt::just 7]",
        ]
    );
}

#[test]
fn pipeline_calls_keep_table_positions_when_list_differences_are_also_in_scope() {
    let source = r#"use std::stats::methods::*
use std::stats::series::diff
use std::stats::dataframe::{dataframe, float_column, lag, row_diff}
use std::stats::frame_groups::{group_frame, lead_within}
my xs = [10.0,15.0,12.0,12.0]
my d = dataframe [float_column "x" xs]
my x = d.floats 0
my g = group_frame [0] d
say: xs.diff 1
say: (x | row_diff 1).options
say: (x.row_diff 1).observed == diff 1 xs
say: (x | lag 2).options
say: (g | lead_within 1 x).options"#;
    let mut out = Vec::new();
    execute(source, &mut out).unwrap();
    assert_eq!(
        String::from_utf8(out).unwrap().lines().collect::<Vec<_>>(),
        [
            "[5.0, -3.0, 0.0]",
            "[nil, just 5.0, just -3.0, just 0.0]",
            "true",
            "[nil, nil, just 10.0, just 15.0]",
            "[nil, nil, just 12.0, nil]",
        ]
    );
}

#[test]
fn masks_and_types_survive_zero_offsets_and_unreachable_rows() {
    let source = r#"use std::stats::dataframe::*
my d = dataframe [int_column "i" [1,2],opt_bool_column "b" [nil,just false],
    str_column "s" ["","NA"],float_column "f" [-0.0,0.0]]
my same:data_frame = d.lag 0
my far = d.lead 123456789012345678901234567890
(same.names,same.schema == d.schema,far.nrows,far.schema == d.schema)
(same.strings 2).required
((d.bools 1).changed 0).options
((d.floats 3).lead 0).required
((d.floats 3).changed 1).options
((d.ints 0).row_diff 0).required
((far.ints 0).missing_count,(far.bools 1).missing_count,(far.strings 2).missing_count,(far.floats 3).missing_count)
((d.lag 2).strings 2).options
((d.lead 1).strings 2).options
((d.floats 3).lag 1).options"#;
    assert_eq!(
        roots(source),
        [
            r#"(["i", "b", "s", "f"], true, 2, true)"#,
            r#"["", "NA"]"#,
            "[opt::nil, opt::just false]",
            "[-0.0, 0.0]",
            "[opt::nil, opt::just false]",
            "[0, 0]",
            "(2, 2, 2, 2)",
            "[opt::nil, opt::nil]",
            r#"[opt::just "NA", opt::nil]"#,
            "[opt::nil, opt::just -0.0]",
        ]
    );
}

#[test]
fn interleaved_composite_keys_use_each_groups_own_order_including_missing_keys() {
    // (a,1) has positions 0,4,6. The other two pairs are (b,1) and
    // (missing,1). Neither (a,2) nor (missing,2) has a neighbour.
    let source = r#"use std::stats::dataframe::*
use std::stats::frame_groups::{group_frame, lag_within, lead_within, row_diff_within, changed_within}
my key = opt_str_column "area" [just "a",just "b",nil,just "a",just "a",nil,just "a",just "b",nil]
my part = int_column "part" [1,1,1,2,1,1,1,1,2]
my amounts = int_column "x" [9007199254740992,4,9,8,9007199254740993,6,9007199254740993,4,0]
my d = dataframe [key,part,amounts]
my g = group_frame [0,1] d
my x = d.ints 2
my prev:int_series = lag_within 1 x g
my after = g.lead 1 d
my delta:int_series = g.row_diff 1 x
my flag:bool_series = changed_within 1 x g
prev.options
(after.ints 2).options
(g.lag 2 x).options
delta.options
flag.options
(after.ints 2).options == (lead_within 1 x g).options
prev.options == ((g.lag 1 d).ints 2).options
delta.options == (row_diff_within 1 x g).options
flag.options == (g.changed 1 x).options
(after.names == d.names,after.schema == d.schema,g.sizes)"#;
    assert_eq!(
        roots(source),
        [
            "[opt::nil, opt::nil, opt::nil, opt::nil, opt::just 9007199254740992, opt::just 9, opt::just 9007199254740993, opt::just 4, opt::nil]",
            "[opt::just 9007199254740993, opt::just 4, opt::just 6, opt::nil, opt::just 9007199254740993, opt::nil, opt::nil, opt::nil, opt::nil]",
            "[opt::nil, opt::nil, opt::nil, opt::nil, opt::nil, opt::nil, opt::just 9007199254740992, opt::nil, opt::nil]",
            "[opt::nil, opt::nil, opt::nil, opt::nil, opt::just 1, opt::just -3, opt::just 0, opt::just 0, opt::nil]",
            "[opt::nil, opt::nil, opt::nil, opt::nil, opt::just true, opt::just true, opt::just false, opt::just false, opt::nil]",
            "true",
            "true",
            "true",
            "true",
            "(true, true, [3, 2, 2, 1, 1])",
        ]
    );
}

#[test]
fn stable_order_and_repeated_rows_define_the_local_sequence() {
    let source = r#"use std::stats::dataframe::*
use std::stats::frame_groups::*
my raw = delimited_frame "," [str_type,int_type,str_type] "k,t,label\na,3,last\na,1,first\nb,2,unique\na,1,tie"
my d = (raw.take_rows [0,1,2,3,3]).arrange [ascending 1]
my g = d.grouped [0]
my state = d.strings 2
state.required
(g.lag 1 state).options
(g.changed 1 state).options
(g.lead 2 state).options"#;
    assert_eq!(
        roots(source),
        [
            r#"["first", "tie", "tie", "unique", "last"]"#,
            r#"[opt::nil, opt::just "first", opt::just "tie", opt::nil, opt::just "tie"]"#,
            "[opt::nil, opt::just true, opt::just false, opt::nil, opt::just true]",
            r#"[opt::just "tie", opt::just "last", opt::nil, opt::nil, opt::nil]"#,
        ]
    );
}

#[test]
fn comparing_a_derived_column_visits_only_observed_pairs_in_input_order() {
    let source = r#"use std::stats::dataframe::*
use std::stats::frame_groups::*
my d = dataframe [int_column "group" [1,2,1,2,1,2,1,2], masked_int_column "n" [1,2,-99,3,4,0,6,-99] [true,true,false,true,true,true,true,false]]
my g = d.grouped [0]
my x = map_float (d.ints 1): \v -> v*0.5
my compare a b =
    if a < 0.0 or b < 0.0: builtin::abort "visited a hidden payload"
    say (a,b)
    b-a
my next_value:float_series = g.lead 1 x
my diff = x.zip_present next_value compare
diff.options
(g.row_diff 1 x).options"#;
    let mut out = Vec::new();
    let values = execute(source, &mut out).unwrap();
    assert_eq!(out, b"(1.0, 1.5)\n(1.5, 0.0)\n(2.0, 3.0)\n");
    assert_eq!(
        values,
        [
            "[opt::nil, opt::just 0.5, opt::nil, opt::just -1.5, opt::just 1.0, opt::nil, opt::nil, opt::nil]",
            "[opt::nil, opt::nil, opt::nil, opt::just 0.5, opt::nil, opt::just -1.5, opt::just 1.0, opt::nil]",
        ]
    );
}

#[test]
fn empty_inputs_and_singletons_keep_their_domains() {
    let source = r#"use std::stats::dataframe::*
use std::stats::frame_groups::*
my d = delimited_frame "," [int_type,float_type,str_type,bool_type] "id,f,s,b"
my g = d.grouped [0]
my t = g.lag 1 d
(t.nrows,t.names,t.schema == d.schema)
(g.lead 2 (d.ints 0)).options
(g.row_diff 0 (d.floats 1)).options
((d.strings 2).changed 1).options
((d.bools 3).lag 0).required
my one = dataframe [str_column "k" ["one"],int_column "x" [1]]
my group = one.grouped [0]
((group.lead 1 one).ints 1).options
(group.lag 0 (one.ints 1)).required"#;
    assert_eq!(
        roots(source),
        [
            r#"(0, ["id", "f", "s", "b"], true)"#,
            "[]",
            "[]",
            "[]",
            "[]",
            "[opt::nil]",
            "[1]",
        ]
    );
}

#[test]
fn even_empty_pairs_preserve_the_element_type_and_require_an_integer_distance() {
    use yu_core::effect::nominal::syntax::{Cause, Prelude};
    use yu_core::recursive::branch::Error;

    let lib = Prelude::standard().unwrap();
    let prefix = r#"use std::stats::dataframe::*
use std::stats::frame_groups::*
my d = dataframe [opt_str_column "s" [nil],opt_bool_column "b" [nil],opt_int_column "i" [nil]]
my g = d.grouped [2]"#;
    for expression in [
        "row_diff 1 (d.strings 0)",
        "g.row_diff 1 (d.bools 1)",
        "(d.ints 2).lag 1.5",
    ] {
        let source = format!("{prefix}\n{expression}");
        let issue = lib.compile_script(source.into()).err().unwrap();
        assert_eq!(
            issue.cause,
            Cause::Branch(Error::Inconsistent),
            "{expression}"
        );
    }
    for expression in [
        "lead true d",
        "my y:float_series = lag 1 (d.ints 2)",
        "my b:int_series = changed 1 (d.bools 1)",
        "my txt:bool_series = lead 2 (d.strings 0)",
    ] {
        let source = format!("{prefix}\n{expression}");
        let issue = lib.compile_script(source.into()).err().unwrap();
        assert_eq!(issue.cause, Cause::InconsistentTypes, "{expression}");
    }
}

#[test]
fn reject_negative_distances_and_misaligned_inputs_even_when_no_values_are_read() {
    aborts(
        r#"use std::stats::frame_groups::*
my d = dataframe [int_column "id" [1,1,2]]
my g = d.grouped [0]
my x = d.ints 0
my short = d.take_rows [0,1]
my bad = int_series {values:[1],present:[true,false]}
my invalid = data_frame {nrows:1,columns:d.columns}"#,
        &[
            ("x.lag (-1)", "negative row offset"),
            ("g.lead (-2) d", "negative row offset"),
            ("row_diff (-1) x", "negative row offset"),
            ("g.changed (-1) x", "negative row offset"),
            ("bad.lag 0", "unequal column lengths"),
            ("bad.lead 99", "unequal column lengths"),
            ("invalid.lead 0", "unequal column lengths"),
            ("g.lag 0 short", "unequal column lengths"),
            ("g.lead 99 (short.ints 0)", "unequal column lengths"),
            ("g.changed 1 bad", "unequal column lengths"),
            ("d.take_rows [-1]", "row index out of bounds"),
        ],
    );
}
