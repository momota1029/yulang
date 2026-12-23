//! Exact sparse decomposition keeps the original dimensions and sample count.
use super::{RunError, close, execute, roots};

const INPUT: &str = "use std::bioc::sparse::*\nuse std::bioc::compact::*\nuse std::bioc::delayed::*\nuse std::bioc::scaled::*\nuse std::bioc::singular::*\n";

#[test]
fn support_retains_integer_coordinates_and_drops_duplicate_cancellations() {
    // Columns 1, 3, 4 stay in ascending order. The smaller of the two
    // adjacent large row IDs has its sole entry in original column 4.
    let src = r#"my a = sparse_matrix 9007199254741001 5 [9007199254740993,9007199254740992,7,7,9007199254740993] [1,4,2,2,3] [2.0,3.0,1.0,-1.0,-5.0]
my small = a.compact_sparse
(a.nonempty_rows,nonempty_cols a)
(small.rows,small.cols,small.data.realize)
my b = sparse_matrix 3 3 [0,0,2,2] [1,2,0,1] [1.0,2.0,3.0,4.0]
b.nonempty_rows
my z = compact_sparse: sparse_matrix 5 4 [] [] []
(z.rows,z.cols,z.data.rows,z.data.cols)"#;
    assert_eq!(
        roots(&format!("{INPUT}{src}")),
        [
            "([9007199254740992, 9007199254740993], [1, 3, 4])",
            "([9007199254740992, 9007199254740993], [1, 3, 4], [[0.0, 0.0, 3.0], [2.0, -5.0, 0.0]])",
            "[0, 2]",
            "([], [], 0, 0)",
        ]
    );
}

#[test]
fn aggregate_row_has_multiplicity_and_expands_back_at_every_empty_position() {
    let src = r#"my a = sparse_matrix 8 4 [5] [2] [8.0]
my fit = run_svd(center=true,block_size=1,a)
my d = singular_values(center=true,a)
my back = fit.reconstruct
my p = run_pca(rank=just 1,a)
my pred = p.predict_rows a
d[0]
fit.d[0]
fit.d[3]
back[5][2]
back[0][2]
back[7][2]
back[5][3]
p.sdev[0]
p.variance[0]
p.x[0][0]
p.x[5][0]
pred[0][0]
pred[5][0]
p.transform.centers[2]"#;
    close(
        &format!("{INPUT}{src}"),
        &[
            56.0_f64.sqrt(),
            56.0_f64.sqrt(),
            0.0,
            7.0,
            -1.0,
            -1.0,
            0.0,
            8.0_f64.sqrt(),
            100.0,
            -1.0,
            7.0,
            -1.0,
            7.0,
            1.0,
        ],
    );
}

#[test]
fn restored_null_vectors_complete_both_original_bases() {
    let src = r#"use std::stats::matrix::*
use std::stats::multivariate::*
my a = sparse_matrix 7 5 [4,1,4] [0,2,3] [3.0,-4.0,4.0]
my fit = run_svd(block_size=8,a)
my gram xs = matmul (transpose xs) xs
my u = gram fit.u
my v = gram fit.v
my identity m = (0..<5).fold true: \ok i ->
    (0..<5).fold ok: \same j ->
        my d = m[i][j]-(if i == j: 1.0 else: 0.0)
        same and d*d < 1.0e-24
(identity u,identity v)
(a.singular_values,fit.d)
my b = a.sparse_transpose
b.run_svd.d
(sparse_matrix 2 5 [] [] []).singular_values"#;
    assert_eq!(
        roots(&format!("{INPUT}{src}")),
        [
            "(true, true)",
            "([5.0, 4.0, 0.0, 0.0, 0.0], [5.0, 4.0, 0.0, 0.0, 0.0])",
            "[5.0, 4.0, 0.0, 0.0, 0.0]",
            "[0.0, 0.0]",
        ]
    );
}

#[test]
fn implicit_zeros_participate_in_centering_and_rms_at_both_extremes() {
    let src = r#"my check x =
    my a = sparse_matrix 4 1 [2] [0] [x]
    my d = singular_values(center=true,scale=true,a)
    my f = fit_column_scale(a)
    my s = scaled_matrix(center=false,a)
    [d[0],f.centers[0]/x,f.scales[0]/x,s.matrix_value [2,0]]
my a = check 1.0e300
my b = check 1.0e-300
a[0]
a[1]
a[2]
a[3]
b[0]
b[1]
b[2]
b[3]"#;
    let row = [3.0_f64.sqrt(), 0.25, 0.5, 3.0_f64.sqrt()];
    close(&format!("{INPUT}{src}"), &row.repeat(2));
}

#[test]
fn scaling_a_missing_column_fails_before_column_compaction() {
    for expr in [
        "run_svd(scale=true,a)",
        "singular_values(center=true,scale=true,a)",
        "run_pca(scale=true,a)",
        "fit_column_scale(a)",
    ] {
        let src = format!("{INPUT}my a = sparse_matrix 4 2 [2] [1] [4.0]\n{expr}");
        let error = execute(&src, &mut Vec::new());
        assert!(
            matches!(&error,Err(RunError::Abort(msg)) if msg.contains("constant feature")),
            "{expr}: {error:?}"
        );
    }
}
