//! Source-backed decompositions through the public modules. The R comparison
//! checks whole subspaces when singular values coincide.
use super::{RunError, close, execute, roots};

const INPUT: &str = "use std::bioc::*\nuse std::bioc::delayed::*\nuse std::bioc::sparse::*\nuse std::bioc::singular::*\nuse std::bioc::pcatools::*\n";

#[test]
fn unscaled_svd_checks_entries_in_the_order_of_the_long_axis() {
    // The second entry of the first logical row is nonfinite. The
    // first entry of the next row must not be requested first.
    let source = r#"my read i j =
    if i == 0 and j == 1: 1.0/0.0
    else if i == 1 and j == 0: builtin::abort "later entry"
    else: 0.0
my m = delayed 5 2 read
"#;
    for expr in [
        "run_svd(block_size=1,m)",
        "singular_values(block_size=3,m)",
        "run_svd(block_size=4,m.delayed_transpose)",
        "singular_values(block_size=9,m.delayed_transpose)",
    ] {
        let code = format!("{INPUT}{source}{expr}");
        let result = execute(&code, &mut Vec::new());
        assert!(
            matches!(&result, Err(RunError::Abort(reason)) if reason.contains("nonfinite matrix entry")),
            "{expr}\n{result:?}"
        );
    }
}

#[test]
fn values_only_match_the_full_decomposition_across_a_partial_block() {
    let code = r#"my test n =
    my m = delayed n 2: \i j -> if i == j: 1.0 else: 0.0
    my d = singular_values(block_size=2,m)
    my a = run_svd(block_size=1,m)
    (d,a.d)
test 5
test 2
test 1"#;
    assert_eq!(
        roots(&format!("{INPUT}{code}")),
        [
            "([1.0, 1.0], [1.0, 1.0])",
            "([1.0, 1.0], [1.0, 1.0])",
            "([1.0], [1.0])",
        ]
    );
}

#[test]
fn zero_matrices_have_orthonormal_bases_and_a_truncated_fit_keeps_the_larger_direction() {
    let code = r#"my a = sparse_matrix 2 3 [] [] []
my fit = a.run_svd
(fit.u,fit.d,fit.v)
fit.reconstruct
my b = delayed_rows [[3.0,0.0],[0.0,4.0],[0.0,0.0]]
b.singular_values
(run_svd(rank=just 1,block_size=1,b)).reconstruct
my c:array (array float) = [[1.0],[2.0],[3.0]]
(delayed_array c).row_sums"#;
    assert_eq!(
        roots(&format!("{INPUT}{code}")),
        [
            "([[1.0, 0.0], [0.0, 1.0]], [0.0, 0.0], [[1.0, 0.0], [0.0, 1.0], [0.0, 0.0]])",
            "[[0.0, 0.0, 0.0], [0.0, 0.0, 0.0]]",
            "[4.0, 3.0]",
            "[[0.0, 0.0], [0.0, 4.0], [0.0, 0.0]]",
            "[1.0, 2.0, 3.0]",
        ]
    );
}

#[test]
fn scale_before_squaring_and_keep_the_full_variance_denominator() {
    let code = r#"my tall = delayed_rows [[3.0e285,0.0],[4.0e285,0.0],[0.0,2.0e285]]
my wide = delayed_rows [[3.0e-300,4.0e-300,0.0],[0.0,0.0,2.0e-300]]
my x = run_svd(block_size=1,tall)
my y = run_svd(block_size=64,wide)
x.d[0]/1.0e285
x.d[1]/1.0e285
y.d[0]/1.0e-300
y.d[1]/1.0e-300
x.reconstruct[1][0]/1.0e285
y.reconstruct[0][1]/1.0e-300
my p = run_pca(center=false,rank=just 1,wide)
p.variance[0]
p.sdev[0]/1.0e-300"#;
    close(
        &format!("{INPUT}{code}"),
        &[5.0, 2.0, 5.0, 2.0, 4.0, 4.0, 2500.0 / 29.0, 5.0],
    );
}

#[test]
fn projecting_by_id_keeps_annotations_and_skips_unused_or_empty_rows() {
    let code = r#"my m = sparsify [[1.0,3.0,0.0,2.0],[4.0,2.0,1.0,0.0],[2.0,2.0,2.0,2.0]]
my r = [["key","unit"],["u","x"],["v","y"],["w","z"]]
my c = [["id","batch"],["a","1"],["b","1"],["c","2"],["d","2"]]
my fit = annotated_pca(remove_var=just 0.25,scale=true,rank=just 2,block_size=2,r,c,m)
(fit.kept,fit.xvars,fit.yvars,fit.components)
fit.feature_data
fit.metadata
my new_data = delayed 3 2: \i j ->
    if i == 0: builtin::abort "discarded row"
    m.matrix_value [i-1,3-j]
my x = fit.project_source ["w","u","v"] new_data
my same i j = (x[i][j]-fit.rotated[3-i][j])*(x[i][j]-fit.rotated[3-i][j]) < 1.0e-24
(same 0 0,same 0 1,same 1 0,same 1 1)
fit.project_source ["u","v"] (delayed 2 0: \i j -> builtin::abort "empty")
my full = pca_source(transposed=true,rank=just 1,m.delayed_transpose)
(full.kept,full.xvars,full.components)
m.pca_source.components"#;
    assert_eq!(
        roots(&format!("{INPUT}{code}")),
        [
            r#"([1, 0], ["v", "u"], ["a", "b", "c", "d"], ["PC1", "PC2"])"#,
            r#"[["key", "unit"], ["v", "y"], ["u", "x"]]"#,
            r#"[["id", "batch"], ["a", "1"], ["b", "1"], ["c", "2"], ["d", "2"]]"#,
            "(true, true, true, true)",
            "[]",
            r#"([0, 1, 2], ["0", "1", "2"], ["PC1"])"#,
            r#"["PC1", "PC2", "PC3"]"#,
        ]
    );
}

#[test]
fn impossible_shapes_and_parameters_fail_before_the_first_entry() {
    for (source, reason) in [
        ("run_svd(rank=just 0,m)", "invalid decomposition rank"),
        ("run_pca(block_size=0,m)", "nonpositive block size"),
        (
            "singular_values(rank=just 3,m)",
            "invalid decomposition rank",
        ),
        (
            "pca_source(remove_var=just 0.5,rank=just 2,m)",
            "invalid decomposition rank",
        ),
        (
            "pca_source(rank=just 9,delayed 9007199254741001 2 read)",
            "invalid decomposition rank",
        ),
        ("run_svd(delayed 0 2 read)", "empty decomposition input"),
        ("run_pca(delayed 1 3 read)", "at least two samples"),
        (
            r#"annotated_pca([["id"],["a"],["a"]],[["id"],["1"],["2"]],m)"#,
            "duplicate identifier",
        ),
        (
            r#"annotated_pca([["id"],["a"]],[["id"],["1"],["2"]],m)"#,
            "wrong feature count",
        ),
        ("(delayed_rows [[1.0],[2.0,3.0]]).rows", "ragged matrix"),
        ("run_pca(sparsify [[4.0],[4.0]])", "no variation for PCA"),
    ] {
        let code = format!(
            "{INPUT}my read i j = builtin::abort \"unexpected read\"\nmy m = delayed 2 2 read\n{source}"
        );
        let result = execute(&code, &mut Vec::new());
        assert!(
            matches!(&result, Err(RunError::Abort(message)) if message.contains(reason)),
            "{source}\n{result:?}"
        );
    }
}

#[test]
fn a_tiny_nonzero_axis_stays_in_its_row_even_when_its_square_underflows() {
    let code = r#"my a = sparse_matrix 4 3 [0,3,2] [0,1,2] [1.0,1.0e-250,1.0e-16]
my s = run_svd(block_size=1,a)
my m = s.reconstruct
s.d[0]
s.d[1]/1.0e-16
s.d[2]/1.0e-250
a.singular_values[2]/1.0e-250
m[1][1]
m[2][2]/1.0e-16
m[3][1]/1.0e-250
my tiny = delayed_rows [[1.0,0.0,0.0],[0.0,1.0e-250,1.0e-250],[0.0,0.0,2.0e-250]]
my t = tiny.run_svd
t.d[1]/1.0e-250
t.d[2]/1.0e-250
t.reconstruct[1][2]/1.0e-250
t.reconstruct[2][2]/1.0e-250"#;
    // The small triangular block has a scaled Gram matrix with trace 6
    // and determinant 4, so its eigenvalues are 3 ± sqrt(5).
    close(
        &format!("{INPUT}{code}"),
        &[
            1.0,
            1.0,
            1.0,
            1.0,
            0.0,
            1.0,
            1.0,
            (3.0 + 5.0_f64.sqrt()).sqrt(),
            (3.0 - 5.0_f64.sqrt()).sqrt(),
            1.0,
            2.0,
        ],
    );
}

#[test]
fn a_rank_one_matrix_stops_before_roundoff_can_flip_a_residual_forever() {
    let code = r#"my x = [4.0,-2.0,4.0,-4.0,2.0,-4.0,4.0,-4.0,-1.0,1.0]
my y = [4.0,1.0,1.0,-2.0,1.0,-1.0,-3.0,2.0]
my a = delayed 10 8 (\i j -> x[i]*y[j])
my d = singular_values(block_size=1,a)
my s = run_svd(block_size=3,a)
d[0]
s.d[0]
d[1]
s.d[1]
s.reconstruct[4][6]"#;
    close(
        &format!("{INPUT}{code}"),
        &[3922.0_f64.sqrt(), 3922.0_f64.sqrt(), 0.0, 0.0, -6.0],
    );
}
