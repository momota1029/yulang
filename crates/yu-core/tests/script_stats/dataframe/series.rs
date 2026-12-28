use super::{aborts, execute, roots};

#[test]
fn named_imports_load_a_series_type_and_only_the_selected_operations() {
    let source = r#"use std::stats::dataframe::{int_series, zip_float as combine}
use std::stats::mean as average
my mean x = x
my a = int_series {values:[2,7,6],present:[true,false,true]}
my b = int_series {values:[3,4,2],present:[true,true,true]}
my x = combine a b: \n p -> 0.5*n*p
(x.options,average x.observed,mean 7)"#;
    assert_eq!(
        roots(source),
        ["([opt::just 3.0, opt::nil, opt::just 6.0], 4.5, 7)"]
    );
}

#[test]
fn named_imports_reject_unselected_private_and_conflicting_names() {
    use yu_core::effect::nominal::syntax::{Cause, Prelude};
    let lib = Prelude::standard().unwrap();
    for (source, cause) in [
        (
            "use std::stats::mean\nmedian [2.0,6.0]",
            Cause::Unknown("median".into()),
        ),
        (
            "use std::stats::dataframe::{int_series, series_length}\nsay 1",
            Cause::Unknown("series_length".into()),
        ),
        (
            "use std::stats::mean as average\nmy average x = x\naverage 7",
            Cause::Duplicate("average".into()),
        ),
    ] {
        let issue = lib.compile_script(source.into()).err().unwrap();
        assert_eq!(issue.cause, cause, "{source}");
    }
}

#[test]
fn mapping_to_a_predicate_keeps_an_unknown_row_out_of_both_branches() {
    let source = r#"use std::stats::dataframe::*
my d = dataframe [
    masked_int_column "x" [0,-99,4,7] [true,false,true,true],
    str_column "yes" ["A","B","C","D"],
    str_column "no" ["a","b","c","d"]]
my x = d.ints 0
my positive i = if i < 0: builtin::abort "hidden" else: i > 0
my active = map_bool x positive
my scaled = map_float x: \n -> n*0.5
my labels = map_str active: \b -> if b: "on" else: ""
my sizes = map_int labels: \s -> s.len
my result = active.if_else (d.strings 1) (d.strings 2)
my skip _ = builtin::abort "unexpected call"
my absent = map_str ((d.take_rows [1,1]).ints 0) skip
my empty:float_series = map_float ((d.take_rows []).ints 0) skip
active.options
x.matching positive
scaled.options
labels.options
sizes.options
result.options
(absent.options,empty.required)"#;
    assert_eq!(
        roots(source),
        [
            "[opt::just false, opt::nil, opt::just true, opt::just true]",
            "[false, false, true, true]",
            "[opt::just 0.0, opt::nil, opt::just 2.0, opt::just 3.5]",
            r#"[opt::just "", opt::nil, opt::just "on", opt::just "on"]"#,
            "[opt::just 0, opt::nil, opt::just 2, opt::just 2]",
            r#"[opt::just "a", opt::nil, opt::just "C", opt::just "D"]"#,
            "([opt::nil, opt::nil], [])",
        ]
    );
}

#[test]
fn every_boolean_choice_and_fallback_agrees_with_optional_cells() {
    fn cells(values: &[Option<bool>]) -> String {
        let cells = values
            .iter()
            .map(|value| match value {
                Some(true) => "just true",
                Some(false) => "just false",
                None => "nil",
            })
            .collect::<Vec<_>>();
        format!("[{}]", cells.join(","))
    }
    let cases = [Some(false), Some(true), None];
    let (mut tests, mut left, mut right) = (Vec::new(), Vec::new(), Vec::new());
    let (mut choices, mut first) = (Vec::new(), Vec::new());
    for test in cases {
        for a in cases {
            for b in cases {
                tests.push(test);
                left.push(a);
                right.push(b);
                choices.push(test.and_then(|t| if t { a } else { b }));
                first.push(a.or(b));
            }
        }
    }
    let source = format!(
        r#"use std::stats::dataframe::*
my d = dataframe [opt_bool_column "test" {t},opt_bool_column "a" {a},opt_bool_column "b" {b}]
my test = d.bools 0
my a = d.bools 1
my b = d.bools 2
(test.if_else a b).options == {choices}
(if_else test a b).options == {choices}
(a.coalesce b).options == {first}
(coalesce a b).options == {first}
((a.coalesce b).coalesce test).options == (a.coalesce (b.coalesce test)).options
a.options == {a} and b.options == {b} and test.options == {t}"#,
        t = cells(&tests),
        a = cells(&left),
        b = cells(&right),
        choices = cells(&choices),
        first = cells(&first),
    );
    assert_eq!(roots(&source), ["true"; 6]);
}

#[test]
fn choose_exact_integers_strings_and_finite_observations_without_a_sentinel() {
    let source = r#"use std::stats::dataframe::*
my d = dataframe [
    opt_int_column "x" [just 0,nil,just 9,just 5],
    opt_int_column "y" [just 1,just 9007199254740993,nil,just 3],
    opt_str_column "u" [just "NA",nil,just "",nil],
    opt_str_column "v" [just "n",just "",just "t",nil],
    masked_float_column "a" [0.0,0.0/0.0,2.5,8.0] [true,false,true,true],
    masked_float_column "b" [1.0,5.0,0.0/0.0,4.0] [true,true,false,true],
    opt_bool_column "test" [just true,just false,just false,nil]]
my t = d.bools 6
my x = d.ints 0
my y = d.ints 1
my u = d.strings 2
my v = d.strings 3
my a = d.floats 4
my b = d.floats 5
(t.if_else x y).options
(x.coalesce y).required
(t.if_else u v).options
(u.coalesce v).options
(t.if_else a b).options
((a.coalesce b).as_column "out").float_data
my e = d.take_rows []
((e.ints 0).coalesce (e.ints 1)).required
((e.bools 6).if_else (e.floats 4) (e.floats 5)).options"#;
    assert_eq!(
        roots(source),
        [
            "[opt::just 0, opt::just 9007199254740993, opt::nil, opt::nil]",
            "[0, 9007199254740993, 9, 5]",
            r#"[opt::just "NA", opt::just "", opt::just "t", opt::nil]"#,
            r#"[opt::just "NA", opt::just "", opt::just "", opt::nil]"#,
            "[opt::just 0.0, opt::just 5.0, opt::nil, opt::nil]",
            "[0.0, 5.0, 2.5, 8.0]",
            "[]",
            "[]",
        ]
    );
}

#[test]
fn reject_misaligned_conditions_and_even_unused_fallbacks() {
    aborts(
        r#"my a = int_series {values:[7],present:[true]}
my b = int_series {values:[],present:[]}
my t = bool_series {values:[true],present:[true]}
my short = bool_series {values:[],present:[]}
my malformed = bool_series {values:[false],present:[]}"#,
        &[
            ("a.coalesce b", "unequal column lengths"),
            ("t.if_else a b", "unequal column lengths"),
            ("if_else short a a", "unequal column lengths"),
            ("if_else malformed a a", "unequal column lengths"),
        ],
    );
}

#[test]
fn selection_needs_a_boolean_condition_and_matching_element_types() {
    use yu_core::effect::nominal::syntax::{Cause, Prelude};
    let lib = Prelude::standard().unwrap();
    for expression in ["n.coalesce p", "if_else test p n", "if_else n p p"] {
        let source = format!(
            r#"use std::stats::dataframe::*
my d = dataframe [int_column "n" [1],float_column "p" [1.0],bool_column "test" [true]]
my n = d.ints 0
my p = d.floats 1
my test = d.bools 2
{expression}"#
        );
        let issue = lib.compile_script(source.into()).err().unwrap();
        assert_eq!(issue.cause, Cause::InconsistentTypes, "{expression}");
    }
}

#[test]
fn zip_visits_each_common_observation_once_in_order_and_keeps_zero() {
    let source = r#"use std::stats::dataframe::*
use std::stats::frame_groups::*
my a = masked_int_column "n" [3,-7,2,0,-9,9] [true,false,true,true,false,true]
my b = masked_float_column "p" [2.5,1.0,-3.0,1.5,-2.0,4.0] [true,true,false,true,false,true]
my d = dataframe [a,b,str_column "k" ["a","c","a","b","c","a"]]
my ns = d.ints 0
my prices = d.floats 1
my amount n p =
    if n < 0 or p < 0.0: builtin::abort "visited a hidden value"
    say: (n,p)
    n*p
my sales = zip_float ns prices amount
my reverse = prices.zip_present ns: \p n -> p*n
my out = d.with_column: sales.as_column "s"
my grouped = (out.grouped [2]).summary 3
sales.options
sales.options == reverse.options
sales.present == d.complete_mask [0,1]
(grouped.floats 3).options
(ns.present,prices.present,d.ncols)"#;
    let mut out = Vec::new();
    let values = execute(source, &mut out).unwrap();
    assert_eq!(
        String::from_utf8(out).unwrap(),
        "(3, 2.5)\n(0, 1.5)\n(9, 4.0)\n"
    );
    assert_eq!(
        values,
        [
            "[opt::just 7.5, opt::nil, opt::nil, opt::just 0.0, opt::nil, opt::just 36.0]",
            "true",
            "true",
            "[opt::just 43.5, opt::nil, opt::just 0.0]",
            "([true, false, true, true, false, true], [true, true, false, true, false, true], 3)",
        ]
    );
}

#[test]
fn distinct_input_and_result_types_preserve_large_integers_and_literal_text() {
    let source = r#"use std::stats::dataframe::*
my numbers = opt_int_column "id" [just 9007199254740993,nil,just 0,just 7]
my flags = opt_bool_column "flag" [just true,just true,just false,nil]
my labels = opt_str_column "tag" [just "NA",just "a",just "",just "b"]
my d = dataframe [numbers,flags,labels]
my x = d.ints 0
my t = d.strings 2
my b = d.bools 1
my n = zip_int t b: \s yes -> if yes: s.len else: 0
my s = zip_str x b: \k yes -> if yes: "%{k}" else: ""
my keep = zip_bool x t: \k label -> k > 0 and label == "NA"
my inc = x.zip_present b: \k yes -> if yes: k+1 else: k
my text = t.zip_present x: \label k -> label+"%{k}"
my active = b.zip_present t: \yes label -> yes and label == "NA"
(n.options,s.options)
keep.options
inc.options
text.options
active.options
((d.with_column: keep.as_column "keep").bools 3).options == keep.options"#;
    assert_eq!(
        roots(source),
        [
            r#"([opt::just 2, opt::just 1, opt::just 0, opt::nil], [opt::just "9007199254740993", opt::nil, opt::just "", opt::nil])"#,
            "[opt::just true, opt::nil, opt::just false, opt::just false]",
            "[opt::just 9007199254740994, opt::nil, opt::just 0, opt::nil]",
            r#"[opt::just "NA9007199254740993", opt::nil, opt::just "0", opt::just "b7"]"#,
            "[opt::just true, opt::just false, opt::just false, opt::nil]",
            "true",
        ]
    );
}

#[test]
fn outer_join_holes_and_repeated_rows_commute_with_pointwise_calculation() {
    let source = r#"use std::stats::dataframe::*
use std::stats::frame_join::*
my qty = dataframe [int_column "id" [3,2,5],int_column "n" [8,4,0]]
my unit = dataframe [int_column "key" [5,3,9],float_column "cost" [3.0,1.5,0.5]]
my both = qty.join_full [0] [0] unit
my value d = zip_float (d.ints 1) (d.floats 2): \n p -> n*p
my ids = [3,2,0,2,1,0]
my before = (both.with_column ((value both).as_column "s")).take_rows ids
my after = value: both.take_rows ids
after.options
(before.floats 3).options == after.options
my no_call _ _ = builtin::abort "unexpected call"
my holes = both.take_rows [3,1]
(zip_float (holes.ints 1) (holes.floats 2) no_call).options
my empty = both.take_rows []
my z:float_series = zip_float (empty.ints 1) (empty.floats 2) no_call
(z.present,z.required)"#;
    assert_eq!(
        roots(source),
        [
            "[opt::nil, opt::just 0.0, opt::just 12.0, opt::just 0.0, opt::nil, opt::just 12.0]",
            "true",
            "[opt::nil, opt::nil]",
            "([], [])",
        ]
    );
}

#[test]
fn malformed_series_stop_before_projecting_rows_or_calling_user_code() {
    aborts(
        r#"my extra = int_series {values:[4,99],present:[true]}
my short = str_series {values:["x"],present:[true,false]}
my fail _ = builtin::abort "called with an invalid series""#,
        &[
            ("extra.options", "unequal column lengths"),
            ("extra.at 0", "unequal column lengths"),
            ("extra.required", "unequal column lengths"),
            ("extra.filled 0", "unequal column lengths"),
            ("extra.matching fail", "unequal column lengths"),
            ("short.map_present fail", "unequal column lengths"),
            ("short.at 1", "unequal column lengths"),
        ],
    );
}

#[test]
fn check_both_value_and_mask_lengths_before_invoking_the_callback() {
    aborts(
        r#"my x = int_series {values:[3],present:[true]}
my y = int_series {values:[2,1],present:[true]}
my z = int_series {values:[2],present:[true,false]}
my w = int_series {values:[2,1],present:[true,true]}
my fail _ _ = builtin::abort "called before validation""#,
        &[
            ("x.zip_present w fail", "unequal column lengths"),
            ("zip_int y x fail", "unequal column lengths"),
            ("zip_bool x z fail", "unequal column lengths"),
            (
                r#"map_str z: \_ -> builtin::abort "called too early""#,
                "unequal column lengths",
            ),
        ],
    );
}

#[test]
fn map_and_zip_accept_anonymous_columns_alongside_nominal_series() {
    let source = r#"use std::stats::dataframe::*
my a=int_series {values:[2,3],present:[true,true]}
my b={values:[7,9],present:[true,false],series_values:[99,99],series_present:[false,true]}
my c={values:[true,false],present:[true,true]}
my d={values:["one","four"],present:[true,true]}
my inc x=map_int x (\v -> v+1)
((inc a).options,(inc b).options)
(zip_int b a (\i j -> i+j)).options
(zip_int a b (\i j -> i+j)).options
(zip_str c d (\k v -> if k: v else: "off")).options"#;
    assert_eq!(
        roots(source),
        [
            "([opt::just 3, opt::just 4], [opt::just 8, opt::nil])",
            "[opt::just 9, opt::nil]",
            "[opt::just 9, opt::nil]",
            r#"[opt::just "one", opt::just "off"]"#,
        ]
    );
    aborts(
        r#"my a=int_series {values:[2,3],present:[true,true]}
my b={values:[7,9],present:[true,false]}
my fail _ _=builtin::abort "callback ran""#,
        &[
            (
                "zip_int b {values:[7],present:[true]} fail",
                "unequal column lengths",
            ),
            (
                "zip_int a {values:[2,3],present:[true]} fail",
                "unequal column lengths",
            ),
        ],
    );
}

#[test]
fn result_type_is_checked_even_when_all_inputs_are_missing() {
    use yu_core::effect::nominal::syntax::{Cause, Prelude};
    use yu_core::recursive::branch::Error;
    let lib = Prelude::standard().unwrap();
    for expression in [
        r#"x.zip_present x: \a b -> "wrong""#,
        r#"zip_bool x x: \a b -> a+b"#,
        r#"map_str x: \a -> a"#,
    ] {
        let source = format!(
            "use std::stats::dataframe::*\nmy d = dataframe [opt_int_column \"n\" [nil]]\nmy x = d.ints 0\n{expression}"
        );
        let issue = lib.compile_script(source.into()).err().unwrap();
        assert_eq!(
            issue.cause,
            Cause::Branch(Error::Inconsistent),
            "{expression}"
        );
    }
}
