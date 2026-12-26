use super::{aborts, execute, roots};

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
        ],
    );
}

#[test]
fn result_type_is_checked_even_when_both_operands_are_missing() {
    use yu_core::effect::nominal::syntax::{Cause, Prelude};
    use yu_core::recursive::branch::Error;
    let lib = Prelude::standard().unwrap();
    for expression in [
        r#"x.zip_present x: \a b -> "wrong""#,
        r#"zip_bool x x: \a b -> a+b"#,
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
