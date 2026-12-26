use super::{aborts, roots};

#[test]
fn adjacent_keys_compare_all_components_and_ignore_hidden_payloads() {
    let source = r#"use std::stats::dataframe::*
use std::stats::frame_groups::*
my a = 9007199254740992
my b = a+1
my flag = bool_column "flag" [true,true,true,false,false,false,false,false,false]
my key = int_column "key" [a,a,b,b,b,b,b,b,b]
my x = float_column "x" [-0.0,0.0,0.0,0.0,1.0,1.0,1.0,1.0,1.0]
my label = masked_str_column "label" ["","","","","","abc","xyz","NA",""] [true,true,true,true,true,false,false,true,true]
my d = dataframe [flag,key,x,label]
my g = d.runs [0,1,2,3]
(g.codes,g.sizes,g.first)
(g.keys.strings 3).options
(g.keys.ints 1).required
(d | group_runs [3]).codes
(d.grouped [3]).codes
(d.runs [0,1]).codes == (group_runs [0,1] d).codes"#;
    assert_eq!(
        roots(source),
        [
            "([0, 0, 1, 2, 3, 4, 4, 5, 6], [2, 1, 1, 1, 2, 1, 1], [0, 2, 3, 4, 5, 7, 8])",
            r#"[opt::just "", opt::just "", opt::just "", opt::just "", opt::nil, opt::just "NA", opt::just ""]"#,
            "[9007199254740992, 9007199254740993, 9007199254740993, 9007199254740993, 9007199254740993, 9007199254740993, 9007199254740993]",
            "[0, 0, 0, 0, 0, 1, 1, 2, 3]",
            "[0, 0, 0, 0, 0, 1, 1, 2, 0]",
            "true",
        ]
    );
}

#[test]
fn runs_keep_parent_identity_and_order_even_after_multiple_splits() {
    // Parent a has states 1,1,2,1. Parent nil has 1,1,1.
    let source = r#"use std::stats::dataframe::*
use std::stats::frame_groups::{group_frame, runs_within, split_before}
my parent = opt_str_column "id" [just "a",nil,just "a",just "a",nil,just "a",nil]
my d = dataframe [parent,int_column "state" [1,1,1,2,1,1,1],int_column "x" [0,1,2,3,4,5,6]]
my g = group_frame [0] d
my r = g | runs_within [1]
(r.codes,r.indices)
(r.keys.names,(r.keys.strings 0).options,(r.keys.ints 1).required)
((r.summary 2).ints 4).required
(r.lag 1: d.ints 2).options
my flags = [false,true,true,true,true,false,false]
my parts = g.split_before flags
(parts.codes,parts.first,parts.sizes)
(parts.keys.strings 0).options
(parts.runs [1]).codes
(r.split_before flags).codes
(g | split_before flags).codes == parts.codes
(g.runs [1]).codes == r.codes"#;
    assert_eq!(
        roots(source),
        [
            "([0, 1, 0, 2, 1, 3, 1], [[0, 2], [1, 4, 6], [3], [5]])",
            r#"(["id", "state"], [opt::just "a", opt::nil, opt::just "a", opt::just "a"], [1, 1, 2, 1])"#,
            "[2, 11, 3, 5]",
            "[opt::nil, opt::nil, opt::just 0, opt::nil, opt::just 1, opt::nil, opt::just 4]",
            "([0, 1, 2, 3, 4, 3, 4], [0, 1, 2, 3, 4], [1, 1, 1, 2, 2])",
            r#"[opt::just "a", opt::nil, opt::just "a", opt::just "a", opt::nil]"#,
            "[0, 1, 2, 3, 4, 5, 4]",
            "[0, 1, 2, 3, 4, 5, 4]",
            "true",
            "true",
        ]
    );
}

#[test]
fn positions_and_edges_count_every_row_and_preserve_input_order() {
    let source = r#"use std::stats::dataframe::*
use std::stats::frame_groups::*
my d = dataframe [int_column "key" [5,4,5,4,3,5,5],
    opt_int_column "value" [nil,just 1,just 2,nil,just 4,just 5,just 6]]
my g = d.grouped [0]
(g.row_index.required,g.reverse_index.required,g.group_size.required)
((index_within g).required == g.row_index.required,(reverse_index_within g).required == g.reverse_index.required)
(size_within g).required == g.group_size.required
((g.first_rows 2).ints 1).options
((g.last_rows 2).ints 1).options
((g | first_rows_within 1).ints 1).options
((g | last_rows_within 1).ints 1).options
((g.first_rows 0).nrows,(g.last_rows 0).schema == d.schema)
((g.first_rows 100000000000000000000).nrows,(g.last_rows 4).nrows)"#;
    assert_eq!(
        roots(source),
        [
            "([0, 0, 1, 1, 0, 2, 3], [3, 1, 2, 0, 0, 1, 0], [4, 2, 4, 2, 1, 4, 4])",
            "(true, true)",
            "true",
            "[opt::nil, opt::just 1, opt::just 2, opt::nil, opt::just 4]",
            "[opt::just 1, opt::nil, opt::just 4, opt::just 5, opt::just 6]",
            "[opt::nil, opt::just 1, opt::just 4]",
            "[opt::nil, opt::just 4, opt::just 6]",
            "(0, true)",
            "(7, 7)",
        ]
    );
}

#[test]
fn empty_runs_keep_the_key_schema_and_derived_positions_are_empty() {
    let source = r#"use std::stats::dataframe::*
use std::stats::frame_groups::*
my d = dataframe [str_column "a" [],bool_column "b" []]
my r = ((d.runs [0]).split_before []).runs [1]
(r.codes,r.indices,r.sizes,r.keys.names,r.keys.schema == d.schema)
(r.row_index.required,r.reverse_index.required,r.group_size.required)
((r.first_rows 1).nrows,(r.last_rows 1).names)"#;
    assert_eq!(
        roots(source),
        [
            r#"([], [], [], ["a", "b"], true)"#,
            "([], [], [])",
            r#"(0, ["a", "b"])"#,
        ]
    );
}

#[test]
fn boundary_flags_and_key_lists_require_different_element_types() {
    use yu_core::effect::nominal::syntax::{Cause, Prelude};
    use yu_core::recursive::branch::Error;

    let lib = Prelude::standard().unwrap();
    let prefix = r#"use std::stats::dataframe::*
use std::stats::frame_groups::*
my d = dataframe [opt_str_column "s" [nil],opt_int_column "i" [nil]]
my g = d.grouped [1]"#;
    for expression in ["g.split_before [1]", "d.runs [false]", "g.runs [1.5]"] {
        let source = format!("{prefix}\n{expression}");
        let issue = lib.compile_script(source.into()).err().unwrap();
        assert_eq!(
            issue.cause,
            Cause::Branch(Error::Inconsistent),
            "{expression}"
        );
    }
}

#[test]
fn invalid_key_lists_boundaries_and_edge_counts_fail_at_the_call() {
    aborts(
        r#"use std::stats::frame_groups::*
my d = dataframe [int_column "a" [1],str_column "b" ["x"]]
my g = d.grouped [0]"#,
        &[
            ("d.runs []", "expected at least one column"),
            ("g.runs [1,1]", "repeated column index"),
            ("d.runs [2]", "column index out of bounds"),
            ("g.runs [0]", "duplicate column"),
            ("g.split_before []", "wrong row mask length"),
            ("g.split_before [false,true]", "wrong row mask length"),
            ("g.first_rows -1", "negative row count"),
            ("g.last_rows -1", "negative row count"),
        ],
    );
}
