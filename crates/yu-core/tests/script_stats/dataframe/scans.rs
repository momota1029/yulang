use super::{aborts, close, execute, roots};

#[test]
fn integer_prefixes_keep_exact_sums_while_counts_include_missing_positions() {
    let source = r#"use std::stats::dataframe::{int_series, float_series, scan_present, running_sum, running_mean, running_min, running_max, running_count}
my x = int_series {values:[42,9007199254740992,1,-90,-9007199254740992],
    present:[false,true,true,false,true]}
my total:int_series = x | running_sum
my avg:float_series = running_mean x
total.options
avg.present
avg.values[2]
avg.values[4] == 1.0/3
(running_count x).required
(running_min x).observed
(running_max x).observed
total.options == x.running_sum.options
avg.options == x.running_mean.options
(x | scan_present 100 (\s v -> s+v)).observed
x.values"#;
    assert_eq!(
        roots(source),
        [
            "[opt::nil, opt::just 9007199254740992, opt::just 9007199254740993, opt::nil, opt::just 1]",
            "[false, true, true, false, true]",
            "4503599627370496.0",
            "true",
            "[0, 1, 2, 2, 3]",
            "[9007199254740992, 1, -9007199254740992]",
            "[9007199254740992, 9007199254740992, 9007199254740992]",
            "true",
            "true",
            "[9007199254741092, 9007199254741093, 101]",
            "[42, 9007199254740992, 1, -90, -9007199254740992]",
        ]
    );
}

#[test]
fn free_functions_accept_each_nominal_series_without_a_frame_projection() {
    let source = r#"use std::stats::dataframe::*
use std::stats::frame_groups::{group_frame, running_count_within, scan_present_within}
my g = group_frame [0]: dataframe [int_column "id" [0,1,0]]
my i = int_series {values:[3,42,4],present:[true,false,true]}
my f = float_series {values:[1.0,0.0,-2.0],present:[true,true,true]}
my b = bool_series {values:[true,false,true],present:[true,false,false]}
my s = str_series {values:["","A",""],present:[false,true,true]}
((running_count i).required,(running_count f).required)
((running_count b).required,(running_count s).required)
((running_count_within i g).required,(running_count_within f g).required)
((running_count_within b g).required,(running_count_within s g).required)
(scan_present_within s "z" (\p v -> "%{p}%{v}") g).options"#;
    assert_eq!(
        roots(source),
        [
            "([1, 1, 2], [1, 2, 3])",
            "([1, 1, 1], [0, 1, 2])",
            "([1, 0, 2], [1, 1, 2])",
            "([1, 0, 1], [0, 1, 1])",
            r#"[opt::nil, opt::just "zA", opt::just "z"]"#,
        ]
    );
}

#[test]
fn interleaved_runs_resume_after_holes_and_restart_on_a_new_head() {
    let source = r#"use std::stats::dataframe::*
use std::stats::frame_groups::{group_frame, running_count_within, running_sum_within,
    running_min_within, running_max_within, running_mean_within, scan_present_within}
my d = dataframe [int_column "id" [1,2,1,2,1,1,2,1],
    opt_float_column "value" [just 3.0,nil,nil,just -4.0,just 7.0,just -1.0,just -2.0,just 1.0]]
my x = d.floats 1
my g = (group_frame [0] d).split_before [false,false,false,false,false,true,false,false]
my total = g | running_sum_within x
my avg = g | running_mean_within x
my count = g | running_count_within x
my lo = running_min_within x g
my hi = running_max_within x g
my s = g | scan_present_within x 2.0 (\p y -> p*y)
total.options
avg.observed
count.required
lo.observed
hi.observed
s.observed
(total.options == (g.running_sum x).options,avg.options == (g.running_mean x).options)
(lo.options == (g.running_min x).options,hi.options == (g.running_max x).options)
(count.options == (g.running_count x).options,s.options == (g.scan_present x 2.0: \p y -> p*y).options)"#;
    assert_eq!(
        roots(source),
        [
            "[opt::just 3.0, opt::nil, opt::nil, opt::just -4.0, opt::just 10.0, opt::just -1.0, opt::just -6.0, opt::just 0.0]",
            "[3.0, -4.0, 5.0, -1.0, -3.0, 0.0]",
            "[1, 0, 1, 1, 2, 1, 2, 2]",
            "[3.0, -4.0, 3.0, -1.0, -4.0, -1.0]",
            "[3.0, -4.0, 7.0, -1.0, -2.0, 1.0]",
            "[6.0, -8.0, 42.0, -2.0, 16.0, -2.0]",
            "(true, true)",
            "(true, true)",
            "(true, true)",
        ]
    );
}

#[test]
fn custom_scans_visit_only_present_cells_in_source_order_with_separate_seeds() {
    let source = r##"use std::stats::dataframe::*
use std::stats::frame_groups::*
my d = dataframe [int_column "k" [1,2,1,2,1,2],
    masked_str_column "tag" ["A","B","hidden","C","D","E"] [true,true,false,true,true,true],
    opt_bool_column "flag" [nil,just false,just true,just false,nil,just true]]
my g = d.grouped [0]
my append s x =
    say: x
    "%{s}%{x}"
my names = g.scan_present (d.strings 1) "#" append
my flags = d.bools 2
say: names.filled "-"
say: (g.running_count: d.strings 1).required
say: (g.scan_present flags false: \a b -> a or b).options
say: (flags.scan_present true: \a b -> a and b).options
say: flags.running_count.required"##;
    let mut out = Vec::new();
    execute(source, &mut out).unwrap();
    assert_eq!(
        String::from_utf8(out).unwrap().lines().collect::<Vec<_>>(),
        [
            "A",
            "B",
            "C",
            "D",
            "E",
            "[#A, #B, -, #BC, #AD, #BCE]",
            "[1, 1, 1, 2, 2, 3]",
            "[nil, just false, just true, just false, nil, just true]",
            "[nil, just false, just false, just false, nil, just false]",
            "[0, 1, 2, 3, 3, 4]",
        ]
    );
}

#[test]
fn compensated_prefixes_and_wide_means_do_not_lose_a_group_after_overflow() {
    close(
        r#"use std::stats::dataframe::*
use std::stats::frame_groups::*
my x = float_series {values:[1.0e100,1.0,-1.0e100],present:[true,true,true]}
x.running_sum.required[2]
x.running_mean.required[2]
my d = dataframe [int_column "g" [1,2,1,2,1,1,1],
    float_column "x" [1.0e308,2.0,1.0e308,8.0,-1.0e308,-1.0e308,1.0]]
my av = (d.grouped [0]).running_mean: d.floats 1
av.required[2]
av.required[3]
av.required[4]
av.required[5]
av.required[6]"#,
        &[1.0, 1.0 / 3.0, 1e308, 5.0, 1e308 / 3.0, 0.0, 0.2],
    );
}

#[test]
fn empty_and_unobserved_series_need_no_input_to_seed_minima_or_callbacks() {
    let source = r#"use std::stats::dataframe::*
use std::stats::frame_groups::*
my d = dataframe [int_column "i" [],float_column "f" [],str_column "s" []]
my g = d.grouped [2]
my i = d.ints 0
my f = d.floats 1
my fail _ _ = builtin::abort "unexpected observation"
((g.running_sum i).options,(g.running_min f).options,(g.running_mean i).options)
((g.scan_present (d.strings 2) "*" fail).required,i.running_max.options,f.running_count.required)
my x = float_series {values:[1.0e308*2.0,-5.0],present:[false,false]}
(x.running_mean.options,x.running_min.options,x.running_max.options)
(x.running_sum.missing_count,x.running_count.required,(x.scan_present 1.0 fail).observed)"#;
    assert_eq!(
        roots(source),
        [
            "([], [], [])",
            "([], [], [])",
            "([opt::nil, opt::nil], [opt::nil, opt::nil], [opt::nil, opt::nil])",
            "(2, [0, 0], [])",
        ]
    );
}

#[test]
fn float_scans_convert_both_the_seed_and_the_step_at_the_state_boundary() {
    let source = r#"use std::stats::dataframe::*
my s = float_series {values:[2.5,3.0],present:[true,true]}
(s.scan_present 0 (\a x -> a+x)).required
(scan_present 0 (\_ _ -> 2) s).required"#;
    assert_eq!(roots(source), ["[2.5, 5.5]", "[2.0, 2.0]"]);
}

#[test]
fn a_missing_input_still_fixes_the_type_of_the_state_and_result() {
    use yu_core::effect::nominal::syntax::{Cause, Prelude};

    let lib = Prelude::standard().unwrap();
    let prefix = r#"use std::stats::dataframe::*
use std::stats::frame_groups::*
my d = dataframe [opt_str_column "s" [nil],opt_bool_column "b" [nil],opt_int_column "i" [nil]]
my g = d.grouped [2]"#;
    for expression in [
        "my x:int_series = running_mean (d.ints 2)",
        "my x:float_series = g.running_sum (d.ints 2)",
        r"my x:int_series = g.scan_present (d.strings 0) 0 (\s _ -> s+1)",
        r"g.scan_present (d.bools 1) false (\s _ -> 0)",
        r"scan_present 0 (\a x -> x > a) (d.ints 2)",
        r"scan_present true (\_ x -> x) (d.ints 2)",
        r#"g.scan_present (d.bools 1) "" (\_ x -> x)"#,
        r"scan_present 0 (\_ x -> x) (str_series {values:[],present:[]})",
    ] {
        let source = format!("{prefix}\n{expression}");
        let issue = lib.compile_script(source.into()).err().unwrap();
        assert_eq!(issue.cause, Cause::InconsistentTypes, "{expression}");
    }
}

#[test]
fn reject_misaligned_arrays_before_callbacks_and_unrepresentable_numeric_results() {
    aborts(
        r#"use std::stats::frame_groups::*
my d = dataframe [int_column "g" [0,0]]
my g = d.grouped [0]
my junk = int_series {values:[1],present:[true,true]}
my short = int_series {values:[0],present:[false]}
my huge = (0..<11).fold 2: \x _ -> x*x
my wide = int_series {values:[huge],present:[true]}
my overflow = float_series {values:[1.0e308,1.0e308],present:[true,true]}
my inf = float_series {values:[1.0e308*2.0],present:[true]}
my fail _ _ = builtin::abort "unexpected observation""#,
        &[
            ("g.scan_present junk 0 fail", "unequal column lengths"),
            ("junk.scan_present 0 fail", "unequal column lengths"),
            ("junk.running_count", "unequal column lengths"),
            ("g.running_mean short", "unequal column lengths"),
            ("g.running_sum short", "unequal column lengths"),
            ("g.running_min junk", "unequal column lengths"),
            ("g.running_count short", "unequal column lengths"),
            ("wide.running_mean", "non-finite running mean"),
            ("overflow.running_sum", "non-finite running sum"),
            ("inf.running_max", "expected finite values"),
        ],
    );
}
