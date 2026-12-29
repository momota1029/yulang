//! The examples use generic measurement matrices. The live Matrix and
//! Bioconductor comparisons exercise the same public module imports.
use super::{RunError, close, execute, roots};

const SPARSE: &str = "use std::bioc::sparse::*\n";
const MARKET: &str = "use std::bioc::matrix_market::*\n";
const EXAMPLE: &str = r#"my m = sparse_matrix 4 3 [2,0,0,3,2] [0,2,1,2,0] [1.0,3.0,-4.0,5.0,2.0]
"#;

#[test]
fn bioc_display_summarizes_storage_and_the_selected_pca_dimensions() {
    let src = r#"use std::bioc::sparse::*
use std::bioc::pcatools::*
my a = sparsify [[1.0,2.0],[0.0,5.0]]
my p = pca_source(rank=just 1,a)
say a
say p
a.say
say: "%{p}"
say: a.show
say: p.show"#;
    let mut out = Vec::new();
    execute(src, &mut out).unwrap();
    let pair = "compressed_matrix(2 x 2, nnz=3)\npca_result(samples=2, kept=2, components=1)\n";
    assert_eq!(out, pair.repeat(3).as_bytes());
}

#[test]
fn column_pointers_address_canonical_rows_and_keep_empty_columns() {
    let src = r#"my m = sparse_matrix 4 5 [2,2,1,0,2,1,1,3,1] [2,0,3,2,0,0,3,4,0] [8.0,1.0,4.0,5.0,2.0,-2.0,-4.0,0.0,1.0]
my p:array int = m.col_ptr
my i:array int = m.row_index
my x:array float = m.values
(p,i,x,m.nnzero)
(m.sparse_value 2 0,m.sparse_value 2 1,m.sparse_value 1 2)
(sparse_columns 4 5 p i x).realize
(from_sparse_entries 4 5 m.sparse_entries).col_ptr
m.sparse_transpose.realize
m.col_ptr"#;
    assert_eq!(
        roots(&format!("{SPARSE}{src}")),
        [
            "([0, 2, 2, 4, 4, 4], [1, 2, 0, 2], [-1.0, 3.0, 5.0, 8.0], 4)",
            "(3.0, 0.0, 0.0)",
            "[[0.0, 0.0, 5.0, 0.0, 0.0], [-1.0, 0.0, 0.0, 0.0, 0.0], [3.0, 0.0, 8.0, 0.0, 0.0], [0.0, 0.0, 0.0, 0.0, 0.0]]",
            "[0, 2, 2, 4, 4, 4]",
            "[[0.0, -1.0, 3.0, 0.0], [0.0, 0.0, 0.0, 0.0], [5.0, 0.0, 8.0, 0.0], [0.0, 0.0, 0.0, 0.0], [0.0, 0.0, 0.0, 0.0]]",
            "[0, 2, 2, 4, 4, 4]",
        ]
    );
}

#[test]
fn huge_integer_rows_and_cancelling_triples_do_not_need_a_dense_column() {
    let src = r#"my n = 9007199254741001
my large = sparse_matrix n 2 [n-1,0,n-2,n-1,n-1] [0,1,1,0,0] [1.0e20,3.0,1.0,2.0,-1.0e20]
(large.nnzero,large.row_index,large.col_sums)
large.col_counts 0.0
large.col_medians
(large.sparse_subset [0,n-2,n-1,n-2] [0,1,1]).realize
(large.sparse_product (sparsify [[1.0],[2.0]])).values
(large.sparse_take_cols [1,0]).col_ptr"#;
    assert_eq!(
        roots(&format!("{SPARSE}{src}")),
        [
            "(3, [9007199254741000, 0, 9007199254740999], [2.0, 4.0])",
            "[9007199254741000, 9007199254740999]",
            "[0.0, 0.0]",
            "[[0.0, 3.0, 3.0], [0.0, 1.0, 1.0], [2.0, 0.0, 0.0], [0.0, 1.0, 1.0]]",
            "[6.0, 2.0, 2.0]",
            "[0, 2, 3]",
        ]
    );
}

#[test]
fn summaries_keep_zero_mass_and_share_the_dense_method_names() {
    let src = r#"use std::bioc::matrix::*
(m.row_sums,m.realize.row_sums)
(m.col_nonzeros,m.row_nonzeros,m.col_means)
(m.row_counts 3.0,m.col_ranges)
(m.col_iqrs,m.row_medians)
m.col_quantiles [0.0,0.25,0.5,0.75,1.0]"#;
    assert_eq!(
        roots(&format!("{SPARSE}{EXAMPLE}{src}")),
        [
            "([-1.0, 0.0, 3.0, 5.0], [-1.0, 0.0, 3.0, 5.0])",
            "([1, 1, 2], [2, 0, 1, 1], [0.75, -1.0, 2.0])",
            "([1, 0, 1, 0], [[0.0, 3.0], [-4.0, 0.0], [0.0, 5.0]])",
            "([0.75, 1.0, 3.5], [0.0, 0.0, 0.0, 0.0])",
            "[[0.0, 0.0, 0.0, 0.75, 3.0], [-4.0, -1.0, 0.0, 0.0, 0.0], [0.0, 0.0, 1.5, 3.5, 5.0]]",
        ]
    );
}

#[test]
fn stable_spreads_cover_both_large_offsets_and_implicit_zeros() {
    let src = r#"my large = sparsify [[1.0e308,1.0e308,0.0,0.0],[1.0e16,1.0e16+2.0,1.0e16,1.0e16+2.0]]
large.row_means[0]
large.row_sds[0]
large.row_vars[1]
m.row_vars[0]
m.col_sds[2]
m.col_mads[2]"#;
    close(
        &format!("{SPARSE}{EXAMPLE}{src}"),
        &[
            5.0e307,
            1.0e308 / 3.0_f64.sqrt(),
            4.0 / 3.0,
            37.0 / 3.0,
            6.0_f64.sqrt(),
            1.4826 * 1.5,
        ],
    );
}

#[test]
fn products_and_joins_use_logical_dimensions_and_preserve_sparsity() {
    let src = r#"m.matvec [1.0,2.0,3.0]
m.crossprod [1.0,2.0,3.0,4.0]
(m.sparse_product m.sparse_transpose).realize
(m.sparse_add m).values
my a = m.sparse_take_rows [0,2]
my b = m.sparse_take_cols [1,0]
(a.sparse_rbind a).col_ptr
(b.sparse_cbind b).row_index
my zero = sparsify [[0.0,4.0,-3.0],[0.0,0.0,0.0],[-3.0,0.0,0.0],[0.0,0.0,-5.0]]
(m.sparse_add zero).nnzero"#;
    assert_eq!(
        roots(&format!("{SPARSE}{EXAMPLE}{src}")),
        [
            "[1.0, 0.0, 3.0, 15.0]",
            "[9.0, -4.0, 23.0]",
            "[[25.0, 0.0, 0.0, 15.0], [0.0, 0.0, 0.0, 0.0], [0.0, 0.0, 9.0, 0.0], [15.0, 0.0, 0.0, 25.0]]",
            "[6.0, -8.0, 6.0, 10.0]",
            "[0, 2, 4, 6]",
            "[0, 2, 0, 2]",
            "0",
        ]
    );
}

#[test]
fn compressed_storage_implements_the_same_block_interface_as_an_ordinary_reader() {
    let src = r#"use std::bioc::delayed::*
my input:array (array float) = [[0.0,2.0],[1.0,0.0],[3.0,4.0]]
my a = sparsify_array input
(a.block [1,0,1] [1,0])
(compress_matrix a.delayed_sparse).realize
a.fold_row_blocks 2 [] (\s start block -> s+[(start,block)])
my z = compress_matrix: delayed 0 3 (\i j -> builtin::abort "unreachable")
(z.rows,z.cols,z.col_ptr,z.col_sums,z.realize,z.sparse_transpose.realize)
(sparsify []).nnzero
(sparsify [[],[]]).realize"#;
    assert_eq!(
        roots(&format!("{SPARSE}{src}")),
        [
            "[[0.0, 1.0], [2.0, 0.0], [0.0, 1.0]]",
            "[[0.0, 2.0], [1.0, 0.0], [3.0, 4.0]]",
            "[(0, [[0.0, 2.0], [1.0, 0.0]]), (2, [[3.0, 4.0]])]",
            "(0, 3, [0, 0, 0, 0], [0.0, 0.0, 0.0], [], [[], [], []])",
            "0",
            "[[], []]",
        ]
    );
}

fn aborts(src: &str, reason: &str) {
    let result = execute(src, &mut Vec::new());
    assert!(
        matches!(&result, Err(RunError::Abort(message)) if message.contains(reason)),
        "{src}\n{result:?}"
    );
}

#[test]
fn sparse_scans_preserve_compensation_and_retry_only_on_overflow() {
    let src = r#"my m = sparsify [[1.0e20,2.0,-1.0e20],[0.0,0.0,0.0],[3.0,0.0,4.0]]
my t = m.sparse_transpose
my x = [1.0,1.0,1.0]
(m.row_sums,m.matvec x,t.col_sums,t.crossprod x)
my big = sparsify [[1.0e308,1.0e308],[-1.0e308,1.0e308]]
(big.row_means[0] == 1.0e308,big.col_means[1] == 1.0e308)
my cancel = sparsify [[1.0e308,1.0e308,-1.0e308,-1.0e308]]
cancel.matvec [1.0,1.0,1.0,1.0]
my z = sparse_matrix 2 0 [] [] []
(z.row_sums,z.matvec [],z.col_means,z.sparse_transpose.row_means)"#;
    assert_eq!(
        roots(&format!("{SPARSE}{src}")),
        [
            "([2.0, 0.0, 7.0], [2.0, 0.0, 7.0], [2.0, 0.0, 7.0], [2.0, 0.0, 7.0])",
            "(true, true)",
            "[0.0]",
            "([0.0, 0.0], [0.0, 0.0], [], [])",
        ]
    );
}

#[test]
fn adding_two_ordered_slices_keeps_gaps_cancellations_and_the_inputs() {
    let src = r#"my a = sparse_columns 4 3 [0,2,2,4] [0,1,0,3] [2.0,-3.0,1.0,7.0]
my b = sparse_columns 4 3 [0,2,3,5] [1,3,2,0,1] [3.0,8.0,4.0,-1.0,9.0]
my c = a.sparse_add b
(c.col_ptr,c.row_index,c.values)
my neg = sparse_columns 4 3 [0,2,2,4] [0,1,0,3] [-2.0,3.0,-1.0,-7.0]
(a.sparse_add neg).col_ptr
(a.values,b.values)"#;
    assert_eq!(
        roots(&format!("{SPARSE}{src}")),
        [
            "([0, 2, 3, 5], [0, 3, 2, 1, 3], [2.0, 8.0, 4.0, 9.0, 7.0])",
            "[0, 0, 0, 0]",
            "([2.0, -3.0, 1.0, 7.0], [3.0, 8.0, 4.0, -1.0, 9.0])",
        ]
    );
}

#[test]
fn compressed_constructors_validate_pointers_indices_and_weights() {
    for (expr, reason) in [
        ("sparse_matrix (-1) 0 [] [] []", "negative matrix extent"),
        ("sparse_matrix 2 2 [0] [1] []", "unequal column lengths"),
        ("sparse_matrix 2 2 [2] [1] [0.0]", "index out of bounds"),
        ("sparse_matrix 2 2 [1] [1] [1.0/0.0]", "nonfinite"),
        (
            "sparse_matrix 2 2 [1,1] [1,1] [1.0e308,1.0e308]",
            "nonfinite sum",
        ),
        ("sparse_columns 2 2 [] [] []", "column pointers"),
        ("sparse_columns 2 2 [0,2,1] [0] [1.0]", "column pointers"),
        (
            "sparse_columns 2 1 [0,2] [1,1] [1.0,1.0]",
            "unordered sparse rows",
        ),
        ("sparse_columns 2 1 [0,1] [1] [0.0]", "nonzero finite"),
        ("sparsify [[1.0],[2.0,3.0]]", "ragged matrix"),
        ("(sparsify [[1.0]]).col_sds", "insufficient observations"),
        ("(sparsify [[1.0]]).matvec []", "vector length"),
        (
            "(sparsify [[1.0e308]]).matvec [2.0]",
            "expected finite values",
        ),
        ("(sparse_matrix 2 0 [] [] []).row_means", "empty sample"),
        ("(sparse_matrix 0 2 [] [] []).col_means", "empty sample"),
        (
            "(sparsify [[1.0e308]]).sparse_add (sparsify [[1.0e308]])",
            "nonfinite sum of sparse entries",
        ),
        ("(sparsify [[1.0]]).sparse_value 1 0", "index out of bounds"),
    ] {
        aborts(&format!("{SPARSE}{expr}"), reason);
    }
}

#[test]
fn coordinate_files_accept_real_integer_and_pattern_triangles() {
    let src = r#"my prefix = "\u{25}\u{25}MatrixMarket matrix coordinate "
my read text = parse_matrix_market (prefix+text)
my m = read "REAL General\r\n\u{25} a comment\r\n3\t2  4\n1 2 -3.5e+1\n\n3 1 .5\n1 2 5.0\n1 1 7\n"
m.realize
matrix_market m
(read "pattern symmetric\n3 3 2\n3 2\n1 1\n").realize
(read "integer skew-symmetric\n3 3 2\n3 2 -3\n3 1 25\n").realize
(read "integer general\n0 3 0\n").col_ptr"#;
    assert_eq!(
        roots(&format!("{SPARSE}{MARKET}{src}")),
        [
            "[[7.0, -30.0], [0.0, 0.0], [0.5, 0.0]]",
            r#""%%MatrixMarket matrix coordinate real general\n3 2 3\n1 1 7.0\n3 1 0.5\n1 2 -30.0\n""#,
            "[[1.0, 0.0, 0.0], [0.0, 0.0, 1.0], [0.0, 1.0, 0.0]]",
            "[[0.0, 0.0, -25.0], [0.0, 0.0, 3.0], [25.0, -3.0, 0.0]]",
            "[0, 0, 0, 0]",
        ]
    );
}

#[test]
fn matrix_market_round_trips_both_binary64_extremes_and_adjacent_numbers() {
    let src = r#"my a = sparsify [[5.0e-324,1.7976931348623157e308,-0.1,0.0,1.0e-100,1.0,1.0000000000000002]]
my b = parse_matrix_market (matrix_market a)
(a.nnzero,b.nnzero,b.cols)
(0..<a.nnzero).fold true (\ok i -> ok and a.values[i] == b.values[i] and a.row_index[i] == b.row_index[i])"#;
    assert_eq!(
        roots(&format!("{SPARSE}{MARKET}{src}")),
        ["(6, 6, 7)", "true"]
    );
}

#[test]
fn matrix_market_never_silently_guesses_a_file_layout_or_coordinate() {
    let prefix = r#"parse_matrix_market "\u{25}\u{25}MatrixMarket matrix "#;
    for (text, reason) in [
        (r"array real general\n2 3", "coordinate data"),
        (
            r"coordinate complex general\n2 2 0",
            "unsupported Matrix Market field",
        ),
        (
            r"coordinate real hermitian\n2 2 0",
            "unsupported Matrix Market symmetry",
        ),
        (r"coordinate pattern symmetric\n3 2 0", "square matrix"),
        (r"coordinate real general\n3 2 1\n", "count mismatch"),
        (r"coordinate real general\n3 2 1\n0 1 2", "out of range"),
        (r"coordinate real general\n3 2 1\n1 2 NaN", "invalid number"),
        (
            r"coordinate real symmetric\n3 3 1\n1 2 3",
            "lower triangular",
        ),
        (
            r"coordinate integer general\n3 3 1\n1 2 0.5",
            "invalid Matrix Market integer",
        ),
        (
            r"coordinate pattern general\n3 3 1\n1 1 4",
            "invalid Matrix Market record",
        ),
        (
            r"coordinate integer skew-symmetric\n3 3 1\n1 1 5",
            "lower triangular",
        ),
    ] {
        aborts(&format!("{MARKET}{prefix}{text}\""), reason)
    }
}

#[test]
fn sparse_midranks_include_the_whole_zero_run_and_keep_shape() {
    let src = r#"use std::bioc::sparse::*
use std::bioc::matrix::*
use std::stats::*
my a = sparsify [[-2.0,0.0,1.0,0.0],[0.0,0.0,0.0,0.0],[4.0,0.0,-1.0,4.0]]
a.row_ranks
a.col_ranks
a.row_weighted_means [1.0,1.0,2.0,0.0]
a.col_weighted_means [1.0,3.0,0.0]
a.summarize_rows sum
a.summarize_cols median
my b = sparse_matrix 4 0 [] [] []
b.row_ranks
b.col_ranks
my c = sparse_matrix 0 4 [] [] []
c.row_ranks
c.col_ranks"#;
    assert_eq!(
        roots(src),
        [
            "[[1.0, 2.5, 4.0, 2.5], [2.5, 2.5, 2.5, 2.5], [3.5, 2.0, 1.0, 3.5]]",
            "[[1.0, 2.0, 3.0, 1.5], [2.0, 2.0, 2.0, 1.5], [3.0, 2.0, 1.0, 3.0]]",
            "[0.0, 0.0, 0.5]",
            "[-0.5, 0.0, 0.25, 0.0]",
            "[-1.0, 0.0, 7.0]",
            "[0.0, 0.0, 0.0, 0.0]",
            "[[], [], [], []]",
            "[[], [], [], []]",
            "[]",
            "[]",
        ]
    );
}

#[test]
fn sparse_summaries_retain_extreme_weights_and_implicit_mass() {
    let src = r#"my a = sparsify [[1.0e300,1.0,-1.0e300,0.0]]
(a.row_weighted_means [1.0,1.0,1.0,1.0])[0]
my b = sparse_matrix 2 1 [0] [0] [1.0e300]
(b.col_weighted_means [1.0e-300,1.0e300])[0]/1.0e-300
my c = sparsify [[-1000.0,-1000.0,1000.0],[0.0,0.0,0.0],[-1000.0,-1000.0,-1000.0]]
c.row_log_sum_exps[0]
c.row_log_sum_exps[1]
c.row_log_sum_exps[2]
my d = sparse_matrix 9007199254741001 1 [10] [0] [-1.0e300]
d.col_log_sum_exps[0]"#;
    close(
        &format!("{SPARSE}{src}"),
        &[
            0.25,
            1.0,
            1000.0,
            3.0_f64.ln(),
            3.0_f64.ln() - 1000.0,
            9007199254741000.0_f64.ln(),
        ],
    );
    for (weights, error) in [
        ("[1.0]", "incompatible weight length"),
        ("[0.0,0.0,0.0]", "positive weight"),
        ("[0.0,1.0,-1.0]", "negative weight"),
    ] {
        aborts(
            &format!("{SPARSE}{EXAMPLE}m.row_weighted_means {weights}"),
            error,
        );
    }
}

#[test]
fn ordered_coordinates_copy_the_rows_and_repeat_pointers_over_empty_runs() {
    let source = r#"my n = 9007199254741111
my a = sparse_matrix n 8 [4,n-1,0,1,n-2] [1,1,4,4,5] [-0.5,1.0,2.0,-3.0,4.0]
my b = sparse_matrix n 8 [n-1,4,0,n-2,1] [1,1,4,5,4] [1.0,-0.5,2.0,4.0,-3.0]
my c = sparse_matrix n 8 [4,n-1,0,0,1,0,n-2] [1,1,4,4,4,5,5] [-0.5,1.0,-2.0,4.0,-3.0,-0.0,4.0]
my d = sparse_matrix n 8 [4,n-1,0,1,n-2,n-2] [1,1,4,4,5,5] [-0.5,1.0,2.0,-3.0,0.5,3.5]
my view (m:compressed_matrix) = (m.col_ptr,m.row_index,m.values)
view a
view b
view c
view d
(sparse_matrix 0 4 [] [] []).col_ptr"#;
    let want = "([0, 0, 2, 2, 2, 4, 5, 5, 5], [4, 9007199254741110, 0, 1, 9007199254741109], [-0.5, 1.0, 2.0, -3.0, 4.0])";
    assert_eq!(
        roots(&format!("{SPARSE}{source}")),
        [want, want, want, want, "[0, 0, 0, 0, 0]"]
    );
}

#[test]
fn validate_the_entire_input_before_combining_duplicate_entries() {
    for (call, reason) in [
        (
            "sparse_matrix 2 2 [1,0,2] [0,0,1] [1.0,1.0,1.0]",
            "index out of bounds",
        ),
        (
            "sparse_matrix 2 2 [0,1,1] [0,0,2] [0.0,1.0,1.0]",
            "index out of bounds",
        ),
        (
            "sparse_matrix 2 2 [0,0,1] [0,0,1] [1.0e308,1.0e308,1.0/0.0]",
            "nonfinite matrix entry",
        ),
    ] {
        aborts(&format!("{SPARSE}{call}"), reason);
    }
}

#[test]
fn construction_keeps_input_arrays_and_only_retains_the_used_output_prefix() {
    let src = r#"my i:array int = [2,1,0,2,1,1,0]
my j:array int = [2,0,1,2,0,1,1]
my x:array float = [4.0,0.5,5.0,-4.0,-0.5,-8.0,1.0]
my a = sparse_matrix 3 4 i j x
(a.col_ptr,a.row_index,a.values)
(i,j,x)
my b = sparse_matrix 1 3 [0,0] [1,1] [2.0,-2.0]
(b.col_ptr,b.row_index,b.values)"#;
    assert_eq!(
        roots(&format!("{SPARSE}{src}")),
        [
            "([0, 0, 2, 2, 2], [0, 1], [6.0, -8.0])",
            "([2, 1, 0, 2, 1, 1, 0], [2, 0, 1, 2, 0, 1, 1], [4.0, 0.5, 5.0, -4.0, -0.5, -8.0, 1.0])",
            "([0, 0, 0, 0], [], [])",
        ]
    );
}

#[test]
fn long_axes_keep_fractional_rank_information_above_the_binary64_integer_limit() {
    // (n-1) * (1-2^-53) = 2^53 - 2^-53. Rounding n-1 first
    // would put this at the third largest observation instead of near 5.
    let src = r#"use std::bioc::missing::*
my n = 9007199254740994
my ps = [0.0,0.5,0.9999999999999999,1.0]
my a = sparse_matrix n 1 [0,1,n-1] [0,0,0] [3.0,5.0,7.0]
my b = sparse_matrix (n+2) 1 [0,1,2,n-1] [0,0,0,0] [3.0,5.0,6.0,7.0]
a.col_quantiles ps
(b.with_missing [2,n] [0,0]).col_observed_quantiles ps
my c = sparse_matrix 18014398509481985 1 [0,1,2] [0,0,0] [-4.0,-2.0,5.0]
c.col_quantiles [2.7755575615628914e-17,0.5,1.0]"#;
    assert_eq!(
        roots(&format!("{SPARSE}{src}")),
        [
            "[[0.0, 0.0, 5.0, 7.0]]",
            "[[0.0, 0.0, 5.0, 7.0]]",
            "[[-3.0, 0.0, 5.0]]",
        ]
    );
}
