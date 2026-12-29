//! MatrixSource adapters and summaries use the same surface for sparse
//! and user-provided readers, including the empty axes.
use super::{RunError, close, execute, roots};

const SOURCES: &str =
    "use std::bioc::delayed::*\nuse std::bioc::sparse::*\nuse std::bioc::scaled::*\n";

#[test]
fn contiguous_reads_start_at_the_first_selected_row_without_expanding_the_axis() {
    let src = r#"my n = 9007199254741011
my m = sparse_columns n 3 [0,1,4,4] [0,4,n-3,n-1] [1.0,8.0,-4.0,7.0]
m.matrix_region (n-3) 1 3 2
matrix_region (n-2) 0 2 3 m.delayed_sparse
my d = delayed 9 8: \i j ->
    if i < 5 or i > 6 or j < 3 or j > 4: builtin::abort "extra cell"
    10.0*i+j
d.matrix_region 5 3 2 2
(d.matrix_region 9 0 0 8,d.matrix_region 0 8 2 0)
my wide = delayed 0 n: \i j -> builtin::abort "empty axis"
(wide.realize,wide.matrix_region 0 0 0 n,wide.map_col_blocks n (\i rows -> builtin::length rows))"#;
    assert_eq!(
        roots(&format!("{SOURCES}{src}")),
        [
            "[[-4.0, 0.0], [0.0, 0.0], [7.0, 0.0]]",
            "[[0.0, 0.0, 0.0], [0.0, 7.0, 0.0]]",
            "[[53.0, 54.0], [63.0, 64.0]]",
            "([], [[], []])",
            "([], [], [0])",
        ]
    );
}

#[test]
fn both_axes_can_fold_into_rows_with_an_unannotated_empty_seed() {
    let src = r#"use std::bioc::delayed::*
use std::bioc::matrix::*
struct summary {start:int, totals:list float}
my a = delayed 3 5: \i j -> 1.0*(i*10+j)
my collect xs i rows = xs+[summary {start:i,totals:rows.col_sums}]
my parts = a.fold_col_blocks 2 [] collect
parts.map (\x -> (x.start,x.totals))
my groups = a.fold_row_blocks 2 [] collect
groups.map (\x -> (x.start,x.totals))
a.map_col_blocks 2 (\start block -> (start,block.row_sums))
a.map_row_blocks 99 (\start block -> (start,block.col_sums))"#;
    assert_eq!(
        roots(src),
        [
            "[(0, [30.0, 33.0]), (2, [36.0, 39.0]), (4, [42.0])]",
            "[(0, [10.0, 12.0, 14.0, 16.0, 18.0]), (2, [20.0, 21.0, 22.0, 23.0, 24.0])]",
            "[(0, [1.0, 21.0, 41.0]), (2, [5.0, 25.0, 45.0]), (4, [4.0, 14.0, 24.0])]",
            "[(0, [30.0, 33.0, 36.0, 39.0, 42.0])]",
        ]
    );
}

#[test]
fn no_blocks_on_empty_axis_and_empty_vectors_on_the_other() {
    let src = r#"my empty = delayed 9007199254741001 0 (\i j -> builtin::abort "unexpected")
empty.fold_col_blocks 2 [] (\a i block -> a+[block])
empty.delayed_transpose.map_row_blocks 3 (\i b -> i)
empty.col_sums
my a = delayed 0 3 (\i j -> builtin::abort "no entries")
a.col_sums
a.map_col_blocks 2 (\i b -> (i,b))
a.delayed_transpose.row_sums
a.delayed_transpose.map_row_blocks 2 (\i b -> (i,b))"#;
    assert_eq!(
        roots(&format!("{SOURCES}{src}")),
        [
            "[]",
            "[]",
            "[]",
            "[0.0, 0.0, 0.0]",
            "[(0, []), (2, [])]",
            "[0.0, 0.0, 0.0]",
            "[(0, [[], []]), (2, [[]])]",
        ]
    );
}

#[test]
fn a_composed_view_only_reads_selected_cells_of_a_custom_source() {
    let src = r#"struct diagonal {extent:int} with:
    impl MatrixSource:
        pub d.matrix_rows = d.extent
        pub d.matrix_cols = d.extent
        pub d.matrix_value ij =
            if ij[0] > 3: builtin::abort "unused row"
            if ij[0] == ij[1]: 1.0 else: 0.0
my d = diagonal {extent:9007199254741001}
my a = delayed_subset [0,2,3,2] [3,0,2,8] d
a.delayed_transpose.delayed_transpose.col_sums
my g = a.delayed_map (\x -> 2.0*x)
(g.delayed_map (\x -> x+1.0)).row_means
my s = compress_matrix a
s.as_delayed.delayed_transpose.row_counts 0.0
((s.delayed_subset [0,1,0] [1]).delayed_subset [1,0] [0]).realize
summarize_source_cols (\xs -> xs[2]) s"#;
    assert_eq!(
        roots(&format!("{SOURCES}{src}")),
        [
            "[1.0, 1.0, 2.0, 0.0]",
            "[1.5, 1.5, 1.5, 1.5]",
            "[3, 3, 2, 4]",
            "[[0.0], [1.0]]",
            "[1.0, 0.0, 0.0, 0.0]",
        ]
    );
}

#[test]
fn rank_and_quantile_results_keep_the_selected_orientation() {
    let src = r#"my s = sparsify [[0.0,2.0,1.0],[0.0,0.0,3.0]]
my a = as_delayed s
a.row_ranks
a.col_ranks
a.col_weighted_means [1.0,1.0]
a.row_quantiles [0.25,0.5,0.75]
a.col_ranges
a.row_iqrs
a.row_counts 0.0
a.col_means"#;
    assert_eq!(
        roots(&format!("{SOURCES}{src}")),
        [
            "[[1.0, 3.0, 2.0], [1.5, 1.5, 3.0]]",
            "[[1.5, 2.0, 1.0], [1.5, 1.0, 2.0]]",
            "[0.0, 1.0, 2.0]",
            "[[0.5, 1.0, 1.5], [0.0, 0.0, 1.5]]",
            "[[0.0, 0.0], [0.0, 2.0], [1.0, 3.0]]",
            "[1.0, 1.5]",
            "[1, 2]",
            "[0.0, 1.0, 2.0]",
        ]
    );
}

#[test]
fn reuse_column_scaling_in_both_directions_and_keep_small_mean_increments() {
    let src = r#"my s = sparsify [[1.0,5.0],[3.0,4.0],[5.0,3.0]]
my fitting = fit_column_scale(s)
(fitting.centers,fitting.scales)
my z = fitting.apply_columns s
z.realize
(fitting.restore_columns z).realize
(scaled_matrix(scale=false,s)).realize
my supplied = column_scale [1.0,4.0] [2.0,0.5]
(supplied.apply_columns s).realize
my a = sparsify [[1.0e16],[1.0e16+2.0]]
(scaled_matrix(scale=false,a)).realize
"#;
    assert_eq!(
        roots(&format!("{SOURCES}{src}")),
        [
            "([3.0, 4.0], [2.0, 1.0])",
            "[[-1.0, 1.0], [0.0, 0.0], [1.0, -1.0]]",
            "[[1.0, 5.0], [3.0, 4.0], [5.0, 3.0]]",
            "[[-2.0, 1.0], [0.0, 0.0], [2.0, -1.0]]",
            "[[0.0, 2.0], [1.0, 0.0], [2.0, -2.0]]",
            "[[-1.0], [1.0]]",
        ]
    );
    close(
        &format!(
            "{SOURCES}my a = sparse_matrix 2 1 [0,1] [0,0] [3.0,4.0]\n(fit_column_scale(center=false,a)).scales[0]"
        ),
        &[5.0],
    );
}

#[test]
fn block_and_scale_errors_are_detected_before_unnecessary_reads() {
    for (source, reason) in [
        (r#"d.fold_col_blocks 0 1 (\s i x -> 2)"#, "block size"),
        (r#"d.map_row_blocks (-1) (\i x -> i)"#, "block size"),
        ("d.matrix_region 2 0 2 2", "region out of bounds"),
        ("d.matrix_region 0 3 0 0", "region out of bounds"),
        ("d.matrix_region 1 0 (-1) 0", "region out of bounds"),
        ("(d.delayed_subset [1] [0,3]).rows", "out of bounds"),
        ("column_scale [0.0] [0.0]", "invalid column scale"),
        (
            "((column_scale [0.0] [1.0]).apply_columns d).cols",
            "incompatible number of columns",
        ),
        (
            "fit_column_scale(sparsify [[2.0],[2.0]])",
            "constant feature",
        ),
        (
            "fit_column_scale(sparsify [[2.0]])",
            "insufficient observations",
        ),
    ] {
        let code = format!(
            "{SOURCES}my d = delayed 3 2 (\\i j -> builtin::abort \"unexpected read\")\n{source}"
        );
        let result = execute(&code, &mut Vec::new());
        assert!(
            matches!(&result, Err(RunError::Abort(message)) if message.contains(reason)),
            "{source}\n{result:?}"
        );
    }
}

#[test]
fn empty_cells_acquire_block_layouts_without_replaying_effects() {
    let src = r#"use std::bioc::delayed::*
use std::bioc::matrix::*
struct summary {start:int, totals:list float}
my a = delayed 3 5: \i j -> 1.0*(i*10+j)
my $parts = []
my &buf = &parts
my before = $parts
my $calls = 0
&buf = a.fold_col_blocks 2 $buf: \out i block ->
    &calls += 1
    out+[summary {start:i,totals:block.col_sums}]
($calls,builtin::length before)
$parts.map (\x -> (x.start,x.totals))"#;
    assert_eq!(
        roots(src),
        [
            "()",
            "(3, 0)",
            "[(0, [30.0, 33.0]), (2, [36.0, 39.0]), (4, [42.0])]"
        ]
    );
    assert_eq!(
        roots(&src.replace("delayed 3 5", "delayed 3 0")),
        ["()", "(0, 0)", "[]"]
    );
}

#[test]
fn a_local_block_accumulator_can_be_specialized_more_than_once() {
    let src = r#"use std::bioc::delayed::*
use std::bioc::matrix::*
my a = delayed 2 3: \i j -> 1.0*(10*i+j)
my build f =
    my $parts = []
    &parts = a.fold_col_blocks 2 $parts: \out i rows -> out+[f i rows]
    $parts
build (\i rows -> i)
build (\i rows -> (i,rows.col_sums))
build (\i rows -> [rows])
build (\i rows -> i+10)"#;
    assert_eq!(
        roots(src),
        [
            "[0, 2]",
            "[(0, [10.0, 12.0]), (2, [14.0])]",
            "[[[[0.0, 1.0], [10.0, 11.0]]], [[[2.0], [12.0]]]]",
            "[10, 12]"
        ]
    );
}

#[test]
fn an_opaque_call_cannot_widen_an_earlier_annotated_read() {
    let src = r#"use std::bioc::delayed::*
use std::bioc::matrix::*
struct summary {start:int, totals:list float}
my a = delayed 3 5: \i j -> 1.0*(i*10+j)
my collect xs i rows = xs+[summary {start:i,totals:rows.col_sums}]
my $parts = []
&parts = []
&parts = a.fold_col_blocks 2 $parts collect
$parts[0].totals"#;
    // Exercise the checker and the VM on the default test stack.
    let lib = super::Prelude::standard().unwrap();
    let program = lib.compile_script(src.into()).unwrap();
    assert_eq!(
        program.run(&mut Vec::new(), 64).unwrap(),
        ["()", "()", "[30.0, 33.0]"]
    );
    for bad in [
        src.replace("my $parts = []", "my $parts: list int = []"),
        src.replace(
            "my $parts = []",
            "my $parts = []\nmy earlier: list int = $parts",
        ),
        src.replace("my $parts = []", "my $parts = []\nmy old = $parts")
            .replace("$parts[0].totals", "my wrong:list int = old"),
    ] {
        assert!(lib.compile_script(bad.into()).is_err());
    }
}
