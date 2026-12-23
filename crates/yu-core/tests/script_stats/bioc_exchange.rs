//! Output boundaries are measured in whole records. A field can span multiple lines.
use super::{RunError, execute, roots};

const IMPORTS: &str = r#"use std::bioc::delayed::*
use std::bioc::sparse::*
use std::bioc::exchange::*
use std::bioc::matrix_market::*
my keep xs s = xs+[s]
"#;

fn printed(src: &str) -> String {
    let mut out = Vec::new();
    execute(&format!("{IMPORTS}{src}"), &mut out).unwrap();
    String::from_utf8(out).unwrap()
}

#[test]
fn coordinates_cross_columns_preserve_empty_columns_and_flush_only_once() {
    let src = r#"my m = sparse_columns 3 5 [0,0,1,1,4,4] [1,0,1,2] [0.5,-4.0,1.0,2.0]
my a = m.fold_mtx_chunks 2 [] keep
my b = fold_mtx_chunks 3 [] keep m
my c = m.fold_mtx_chunks 9 [] keep
a
b
(builtin::length c,(c.join "") == m.matrix_market)
(sparse_matrix 0 0 [] [] []).fold_mtx_chunks 1 [] keep"#;
    assert_eq!(
        roots(&format!("{IMPORTS}{src}")),
        [
            r#"["%%MatrixMarket matrix coordinate real general\n3 5 4\n", "2 2 0.5\n1 4 -4.0\n", "2 4 1.0\n3 4 2.0\n"]"#,
            r#"["%%MatrixMarket matrix coordinate real general\n3 5 4\n", "2 2 0.5\n1 4 -4.0\n2 4 1.0\n", "3 4 2.0\n"]"#,
            "(2, true)",
            r#"["%%MatrixMarket matrix coordinate real general\n0 0 0\n"]"#,
        ]
    );
}

#[test]
fn printed_market_keeps_binary64_extremes_and_empty_axes() {
    let src = r#"my x = sparsify [[5.0e-324,1.7976931348623157e308,-0.1,0.0,1.0000000000000002]]
print_mtx(block_size=1,x)
print_mtx(sparse_matrix 7 0 [] [] [])"#;
    let output = printed(src);
    let mut lines = output.lines();
    let header = "%%MatrixMarket matrix coordinate real general";
    assert_eq!(lines.next(), Some(header));
    assert_eq!(lines.next(), Some("1 5 4"));
    for (j, expected) in [
        (1, f64::from_bits(1)),
        (2, f64::MAX),
        (3, -0.1),
        (5, 1.0 + f64::EPSILON),
    ] {
        let line = lines.next().unwrap();
        let value = line.strip_prefix(&format!("1 {j} ")).unwrap();
        assert_eq!(value.parse::<f64>().unwrap(), expected);
    }
    assert_eq!(lines.collect::<Vec<_>>(), [header, "7 0 0"]);
    assert!(output.ends_with('\n'));
}

#[test]
fn quote_identifiers_without_splitting_multiline_records() {
    let src = r#"my m = delayed_rows [[-0.0,-1.25,1.0],[3.5,2.0,7.0]]
my rows = ["\u{22}","港\u{22}\u{22}B"]
my cols = ["\u{22}a\u{22}","a,\r\nb","x\ty"]
my a = m.fold_csv_chunks 1 [] keep rows cols
my b = fold_tsv_chunks 2 [] keep rows cols m
my _ = print_csv(block_size=1,rows,cols,m)
my _ = print_tsv(rows,cols,m)
(builtin::length a,builtin::length b)
a[1]
a[2]"#;
    let mut out = Vec::new();
    let result = execute(&format!("{IMPORTS}{src}"), &mut out).unwrap();
    assert_eq!(
        result,
        [
            "(3, 2)",
            r#""\"\"\"\",-0.0,-1.25,1.0\n""#,
            r#""\"港\"\"\"\"B\",3.5,2.0,7.0\n""#
        ]
    );
    assert_eq!(
        String::from_utf8(out).unwrap(),
        concat!(
            ",\"\"\"a\"\"\",\"a,\r\nb\",\"x\ty\"\n",
            "\"\"\"\",-0.0,-1.25,1.0\n\"港\"\"\"\"B\",3.5,2.0,7.0\n",
            "\t\"\"\"a\"\"\"\t\"a,\r\nb\"\t\"x\ty\"\n",
            "\"\"\"\"\t-0.0\t-1.25\t1.0\n\"港\"\"\"\"B\"\t3.5\t2.0\t7.0\n"
        )
    );
}

#[test]
fn matrix_source_sends_one_write_per_block_in_row_order_and_a_separate_header() {
    let src = r#"struct counters {} with:
    impl MatrixSource:
        pub m.matrix_rows = 2
        pub m.matrix_cols = 2
        pub m.matrix_value ij =
            if ij[0] == 0: if ij[1] == 0: 1.0 else: 2.0
            else: if ij[1] == 0: 3.0 else: 4.0
our track (a:[out] _) = catch a:
    out::write s,k ->
        print ("|"+s)
        track (k ())
track: print_csv(block_size=1,["a","b"],["x","y"],counters {})
track: print_tsv([],["z"],delayed 0 1 (\i j -> builtin::abort "no values"))"#;
    assert_eq!(
        printed(src),
        concat!(
            "|,\"x\",\"y\"\n",
            "|\"a\",1.0,2.0\n",
            "|\"b\",3.0,4.0\n",
            "|\t\"z\"\n"
        )
    );
}

#[test]
fn a_stopped_callback_does_not_force_the_next_block() {
    let src = r#"my stop count block = if count == 1: builtin::abort "stop" else: count+1
my m = delayed 2 1: \i j -> if i == 0: 1.0 else: builtin::abort "too far"
m.fold_csv_chunks 1 0 stop ["a","b"] ["x"]"#;
    let result = execute(&format!("{IMPORTS}{src}"), &mut Vec::new());
    assert!(matches!(result, Err(RunError::Abort(s)) if s.as_ref() == "stop"));
}

#[test]
fn reject_bad_metadata_before_output_and_never_send_an_incomplete_record() {
    let setup = r#"my bad = delayed 2 2: \i j -> if i+j == 2: 1.0/0.0 else: 1.0
my rows = ["r","s"]
my cols = ["a","b"]
"#;
    for (call, reason, prefix) in [
        (
            "print_mtx(block_size=0,sparsify [[1.0]])",
            "nonpositive",
            "",
        ),
        ("print_csv(block_size=-1,rows,cols,bad)", "nonpositive", ""),
        ("print_tsv(rows,[\"a\"],bad)", "dimensions", ""),
        (
            "print_csv([],[],delayed 0 0 (\\i j -> 0.0))",
            "no file columns",
            "",
        ),
        (
            "print_csv([\"a\",\"a\"],cols,bad)",
            "duplicate identifier",
            "",
        ),
        ("print_csv(rows,[\"a\",\"\"],bad)", "empty identifier", ""),
        (
            "print_tsv(block_size=1,rows,cols,bad)",
            "nonfinite",
            "\t\"a\"\t\"b\"\n\"r\"\t1.0\t1.0\n",
        ),
        ("print_csv(rows,cols,bad)", "nonfinite", ",\"a\",\"b\"\n"),
    ] {
        let mut out = Vec::new();
        let result = execute(&format!("{IMPORTS}{setup}{call}"), &mut out);
        assert!(
            matches!(&result, Err(RunError::Abort(s)) if s.contains(reason)),
            "{call}: {result:?}"
        );
        assert_eq!(String::from_utf8(out).unwrap(), prefix, "{call}");
    }
}

#[test]
fn selected_market_cells_include_mirrors_and_expand_repeats_after_aggregation() {
    let src = r#"my text = "\u{25}\u{25}MatrixMarket matrix coordinate integer symmetric\n4 4 4\n1 1 10\n3 1 5\n3 1 -2\n4 2 7\n"
my select rows cols = parse_matrix_market_subset rows cols text
my compare rows cols =
    my direct = select rows cols
    my via_full = (parse_matrix_market text).sparse_subset rows cols
    direct.matrix_market == via_full.matrix_market
(select [2,0,0,1] [0,2,3,2]).realize
compare [2,0,0,1] [0,2,3,2]
compare [2,0,1] [0,2,3]
compare [] [0,2]
compare [1,1] []
my skew = "\u{25}\u{25}MatrixMarket matrix coordinate pattern skew-symmetric\n3 3 2\n3 1\n2 1\n"
(parse_matrix_market_subset [0,2] [2,0] skew).realize"#;
    assert_eq!(
        roots(&format!("{IMPORTS}{src}")),
        [
            "[[3.0, 0.0, 0.0, 0.0], [10.0, 3.0, 0.0, 3.0], [10.0, 3.0, 0.0, 3.0], [0.0, 0.0, 7.0, 0.0]]",
            "true",
            "true",
            "true",
            "true",
            "[[-1.0, 0.0], [0.0, 1.0]]",
        ]
    );
}
