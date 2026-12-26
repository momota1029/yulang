use super::{aborts, roots};

#[test]
fn a_copy_does_not_restart_the_limit_and_a_hole_is_not_a_sentinel_value() {
    let source = r#"use std::stats::dataframe::{int_series, carry_forward, carry_backward,
    carry_forward_limit, carry_backward_limit, rows_since_present, rows_until_present, gap_size}
my a = 9007199254740993
my x = int_series {values:[11,a,0,2,3,0,19],present:[false,true,false,false,false,true,false]}
my prior:int_series = x | carry_forward_limit 1
my later = carry_backward_limit 2 x
prior.options
later.options
(x.rows_since_present.filled (-1),x.rows_until_present.filled (-1))
x.gap_size.required
(x.carry_forward_limit 0).options == x.options
(x.carry_backward_limit 0).options == x.options
(x.carry_forward_limit a).options == (carry_forward x).options
(x.carry_backward_limit a).options == (carry_backward x).options
(prior.options == (x.carry_forward_limit 1).options,later.options == (x.carry_backward_limit 2).options)
((rows_since_present x).options == x.rows_since_present.options,(rows_until_present x).options == x.rows_until_present.options)
(gap_size x).required == x.gap_size.required
(x.values,x.present)"#;
    assert_eq!(
        roots(source),
        [
            "[opt::nil, opt::just 9007199254740993, opt::just 9007199254740993, opt::nil, opt::nil, opt::just 0, opt::just 0]",
            "[opt::just 9007199254740993, opt::just 9007199254740993, opt::nil, opt::just 0, opt::just 0, opt::just 0, opt::nil]",
            "([-1, 0, 1, 2, 3, 0, 1], [1, 0, 3, 2, 1, 0, -1])",
            "[1, 0, 3, 3, 3, 0, 1]",
            "true",
            "true",
            "true",
            "true",
            "(true, true)",
            "(true, true)",
            "true",
            "([11, 9007199254740993, 0, 2, 3, 0, 19], [false, true, false, false, false, true, false])",
        ]
    );
}

#[test]
fn other_groups_do_not_consume_a_step_and_repeated_key_labels_cannot_join_runs() {
    let source = r#"use std::stats::dataframe::*
use std::stats::frame_groups::{group_frame, carry_forward_within, carry_backward_within,
    carry_forward_limit_within, carry_backward_limit_within, rows_since_present_within,
    rows_until_present_within, gap_size_within}
my d = dataframe [int_column "id" [1,2,1,1,2,1,2,3],
    opt_int_column "x" [just 2,nil,nil,nil,just 1,just 9,nil,nil]]
my x = d.ints 1
my g = group_frame [0] d
my r = g.split_before [false,false,false,true,false,false,false,false]
my left = g | carry_forward_limit_within 1 x
my right = g | carry_backward_limit_within 1 x
(left.filled (-1),right.filled (-1))
((g.rows_since_present x).filled (-1),(g.rows_until_present x).filled (-1))
((g.gap_size x).required,x.gap_size.required)
((r.carry_forward x).filled (-1),(r.carry_backward x).filled (-1))
((r.gap_size x).required,(r.rows_since_present x).filled (-1))
((g.carry_forward_limit 1 x).options == left.options,(g.carry_backward_limit 1 x).options == right.options)
((carry_forward_within x r).options == (r.carry_forward x).options,(carry_backward_within x r).options == (r.carry_backward x).options)
((r | rows_since_present_within x).options == (r.rows_since_present x).options,(r | rows_until_present_within x).options == (r.rows_until_present x).options)
(r | gap_size_within x).required == (r.gap_size x).required"#;
    assert_eq!(
        roots(source),
        [
            "([2, -1, 2, -1, 1, 9, 1, -1], [2, 1, -1, 9, 1, 9, -1, -1])",
            "([0, -1, 1, 2, 0, 0, 1, -1], [0, 1, 2, 1, 0, 0, -1, -1])",
            "([0, 1, 2, 2, 0, 0, 1, 1], [0, 3, 3, 3, 0, 0, 2, 2])",
            "([2, -1, 2, -1, 1, 9, 1, -1], [2, 1, -1, 9, 1, 9, -1, -1])",
            "([0, 1, 1, 1, 0, 0, 1, 1], [0, -1, 1, -1, 0, 0, 1, -1])",
            "(true, true)",
            "(true, true)",
            "(true, true)",
            "true",
        ]
    );
}

#[test]
fn carried_strings_and_flags_stay_typed_including_missing_keys_and_empty_strings() {
    let source = r#"use std::stats::dataframe::*
use std::stats::frame_groups::*
my d = dataframe [opt_str_column "k" [nil,just "",nil,just "",nil,just ""],
    masked_str_column "s" ["NA","hidden","private","","","x"] [true,false,false,true,true,true],
    opt_bool_column "b" [nil,just false,just true,nil,nil,nil]]
my g = d.grouped [0]
my s = d.strings 1
my b = d.bools 2
my label:str_series = g.carry_forward s
my flags:bool_series = g.carry_backward b
label.filled "?"
flags.options
(g.carry_forward b).options
((g.gap_size b).required,b.gap_size.required)
((carry_backward s).required,s.carry_forward.required)
((carry_forward_limit 1 b).filled false,b.rows_since_present.filled (-1))
(g.rows_until_present s).required"#;
    assert_eq!(
        roots(source),
        [
            r#"["NA", "?", "NA", "", "", "x"]"#,
            "[opt::just true, opt::just false, opt::just true, opt::nil, opt::nil, opt::nil]",
            "[opt::nil, opt::just false, opt::just true, opt::just false, opt::just true, opt::just false]",
            "([1, 0, 0, 2, 1, 2], [1, 0, 0, 3, 3, 3])",
            r#"(["NA", "", "", "", "", "x"], ["NA", "NA", "NA", "", "", "x"])"#,
            "([false, false, true, true, false, false], [-1, 0, 0, 1, 2, 3])",
            "[0, 1, 1, 0, 0, 0]",
        ]
    );
}

#[test]
fn row_spacing_and_time_spacing_can_differ_within_each_interleaved_group() {
    let source = r#"use std::stats::dataframe::*
use std::stats::frame_groups::*
my base = 9007199254740992
my d = dataframe [int_column "id" [1,2,1,1,2,1,2,3],
    opt_int_column "x" [just 2,nil,nil,nil,just 1,just 9,nil,nil],
    int_column "time" [base,0,base+1,base+3,9,base+7,10,6],
    opt_float_column "y" [just 4.0,nil,nil,nil,just 0.5,just 16.0,nil,nil],
    float_column "distance" [0.0,1.0,1.0,3.0,5.0,4.0,6.0,3.0]]
my x = d.ints 1
my time = d.ints 2
my y = d.floats 3
my distance = d.floats 4
my g = d.grouped [0]
my timed:float_series = g.interpolate_at time x
my along = g.interpolate_at distance y
my even = g.interpolate_rows y
timed.options
along.observed
even.observed
(g.interpolate_at time y).present
(g.interpolate_at distance x).observed
(timed.options == (g | interpolate_at_within time x).options,even.options == (g | interpolate_rows_within y).options)
my separated = g.split_before [false,false,false,true,false,false,false,false]
(separated.interpolate_at time x).options == (map_float x: \v -> v*1.0).options
(x.present,y.present)"#;
    assert_eq!(
        roots(source),
        [
            "[opt::just 2.0, opt::nil, opt::just 3.0, opt::just 5.0, opt::just 1.0, opt::just 9.0, opt::nil, opt::nil]",
            "[4.0, 7.0, 13.0, 0.5, 16.0]",
            "[4.0, 8.0, 12.0, 0.5, 16.0]",
            "[true, false, true, true, true, true, false, false]",
            "[2.0, 3.75, 7.25, 1.0, 9.0]",
            "(true, true)",
            "true",
            "([true, false, false, false, true, true, false, false], [true, false, false, false, true, true, false, false])",
        ]
    );
}

#[test]
fn interpolate_with_exact_weights_before_rounding_and_never_extrapolate() {
    let source = r#"use std::stats::dataframe::{float_series, int_series, interpolate_rows, interpolate_at}
my t = int_series {values:[0,10,22,54,75],present:[true,true,true,true,true]}
my x = float_series {values:[0.0,1.5,1.0e308*2.0,12.5,0.0],present:[false,true,false,true,false]}
x.interpolate_rows.options
(x.interpolate_at t).options
((x | interpolate_at t).options == (x.interpolate_at t).options,(interpolate_rows x).options == x.interpolate_rows.options)
my a = 9007199254740992
my i = int_series {values:[a+1,7,a+2],present:[true,false,true]}
i.interpolate_rows.required[1] == 9007199254740994.0
my y = float_series {values:[-1.0e308,1.0e308*2.0,1.0e308],present:[true,false,true]}
my u = float_series {values:[-1.0e308,0.0,1.0e308],present:[true,true,true]}
((y.interpolate_at u).required[1],y.interpolate_rows.required[1])
my small = float_series {values:[0.0,11.0,1.0e-323],present:[true,false,true]}
small.interpolate_rows.required[1] == 5.0e-324
my late = int_series {values:[0,a,a+1],present:[true,true,true]}
my z = int_series {values:[a+1,7,0],present:[true,false,true]}
(z.interpolate_at late).required[1]
x.present"#;
    assert_eq!(
        roots(source),
        [
            "[opt::nil, opt::just 1.5, opt::just 7.0, opt::just 12.5, opt::nil]",
            "[opt::nil, opt::just 1.5, opt::just 4.5, opt::just 12.5, opt::nil]",
            "(true, true)",
            "true",
            "(0.0, 0.0)",
            "true",
            "1.0",
            "[false, true, false, true, false]",
        ]
    );
}

#[test]
fn empty_and_wholly_missing_groups_can_have_no_anchor_in_either_direction() {
    let source = r#"use std::stats::dataframe::*
use std::stats::frame_groups::*
my d = dataframe [int_column "id" [],float_column "x" []]
my x = d.floats 1
my g = d.grouped [0]
(x.carry_forward.required,(g.carry_backward x).options,x.rows_until_present.options)
((g.gap_size x).required,(g.interpolate_at (d.ints 0) x).options,x.interpolate_rows.required)
my m = float_series {values:[1.0e308*2.0,0.0,1.0],present:[false,false,false]}
(m.carry_forward.options,m.carry_backward.options)
(m.gap_size.required,m.rows_since_present.missing_count,m.rows_until_present.missing_count)
m.interpolate_rows.options
my y = float_series {values:[-0.0,7.0,2.0],present:[true,false,true]}
((y.carry_forward_limit 1).present,(y.carry_backward_limit 1).required[1])"#;
    assert_eq!(
        roots(source),
        [
            "([], [], [])",
            "([], [], [])",
            "([opt::nil, opt::nil, opt::nil], [opt::nil, opt::nil, opt::nil])",
            "([3, 3, 3], 3, 3)",
            "[opt::nil, opt::nil, opt::nil]",
            "([true, true, true], 2.0)",
        ]
    );
}

#[test]
fn invalid_carry_limits_and_misaligned_series_are_rejected_before_projection() {
    aborts(
        r#"use std::stats::frame_groups::*
my g = group_frame [0]: dataframe [int_column "id" [1,2,1]]
my empty = bool_series {values:[],present:[]}
my bad = int_series {values:[1],present:[true,false,false]}
my short = int_series {values:[1,2],present:[false,false]}"#,
        &[
            ("empty.carry_forward_limit (-1)", "negative carry limit"),
            ("bad.carry_backward", "unequal column lengths"),
            ("g.rows_since_present short", "unequal column lengths"),
            ("g.rows_until_present bad", "unequal column lengths"),
            ("g.gap_size short", "unequal column lengths"),
            ("g.interpolate_rows short", "unequal column lengths"),
            ("g.carry_backward_limit 0 short", "unequal column lengths"),
        ],
    );
}

#[test]
fn coordinates_are_checked_within_each_group_even_without_interior_gaps() {
    aborts(
        r#"use std::stats::frame_groups::*
my d = dataframe [int_column "id" [1,2,1],int_column "bad" [8,1,7],int_column "dup" [8,1,8]]
my g = d.grouped [0]
my c = d.ints 0
my missing = int_series {values:[1,2,3],present:[true,false,true]}
my short = int_series {values:[1,2],present:[true,true]}
my huge = (0..<11).fold 2: \x _ -> x*x
my unrepresentable = int_series {values:[huge],present:[true]}
my inf = float_series {values:[1.0,1.0e308*2.0,3.0],present:[true,true,true]}"#,
        &[
            ("g.interpolate_at (d.ints 1) c", "coordinates must increase"),
            ("g.interpolate_at (d.ints 2) c", "coordinates must increase"),
            (
                "g.interpolate_at missing c",
                "missing interpolation coordinate",
            ),
            ("c.interpolate_at short", "unequal column lengths"),
            ("c.interpolate_at inf", "expected finite values"),
            ("inf.interpolate_rows", "non-finite interpolation value"),
            (
                "unrepresentable.interpolate_rows",
                "non-finite interpolation value",
            ),
        ],
    );
}

#[test]
fn missing_payloads_still_determine_the_limit_axis_and_result_types() {
    use yu_core::effect::nominal::syntax::{Cause, Prelude};
    use yu_core::recursive::branch::Error;

    let lib = Prelude::standard().unwrap();
    let prefix = r#"use std::stats::dataframe::*
use std::stats::frame_groups::*
my d = dataframe [opt_int_column "x" [nil],opt_bool_column "ok" [nil],opt_str_column "z" [nil]]
my g = d.grouped [2]"#;
    let reject = |expression: &str| {
        let source = format!("{prefix}\n{expression}");
        lib.compile_script(source.into()).err().unwrap().cause
    };
    for expression in [
        "g.carry_backward_limit false (d.ints 0)",
        "my x:int_series = interpolate_rows (d.ints 0)",
        "my x:int_series = g.carry_forward (d.strings 2)",
        "my x:bool_series = (d.bools 1).rows_since_present",
        "my x:float_series = (d.ints 0).gap_size",
    ] {
        assert_eq!(reject(expression), Cause::InconsistentTypes, "{expression}");
    }
    assert_eq!(
        reject("(d.bools 1).carry_forward_limit 0.5"),
        Cause::Branch(Error::Inconsistent)
    );
    // Only numeric series have a linear interpolation and a coordinate axis.
    for expression in [
        "g.interpolate_at (d.bools 1) (d.ints 0)",
        "interpolate_rows (d.bools 1)",
        "g.interpolate_rows (d.strings 2)",
    ] {
        let source = format!("{prefix}\n{expression}");
        assert!(lib.compile_script(source.into()).is_err(), "{expression}");
    }
}
