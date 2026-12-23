//! Partial decompositions, their accuracy contracts and PCAtools adapters.
use super::{RunError, close, execute, roots};

const INPUT: &str = "use std::bioc::delayed::*\nuse std::bioc::sparse::*\nuse std::bioc::singular::*\nuse std::bioc::randomized::*\n";
const SAME: &str = r#"my same_pair (a: list float) (b: list float) =
    builtin::length a == 2 and builtin::length b == 2 and a[0] == b[0] and a[1] == b[1]
"#;
const MATRIX: &str =
    "my m = sparse_matrix 8 4 [0,1,3,7,3,1] [0,1,2,3,1,2] [6.0,5.0,3.0,0.3,3.0,-2.0]\n";
const LABELS: &str = r#"use std::bioc::pcatools::*
my samples = [["id"],["a"],["b"],["c"],["d"],["e"],["f"],["g"],["h"]]
my features = [["id"],["L"],["M"],["N"],["P"]]
"#;

#[test]
fn seeded_sketch_keeps_full_energy_and_predicts_on_all_original_rows() {
    let src = r#"my s = run_random_svd(oversample=1,iterations=1,seed=42,2,m)
my d = random_singular_values(oversample=1,iterations=1,seed=42,2,m)
my p = run_random_pca(oversample=1,iterations=1,seed=42,2,m)
my y = p.predict_rows m
s.d[0]
s.d[1]
d[0]
d[1]
p.sdev[0]
p.sdev[1]
p.variance[0]
p.variance[1]
y[2][0]-p.x[2][0]
y[0][1]-p.x[0][1]
y[7][0]-p.x[7][0]"#;
    // Independent QR and SVD as in tools/bioc/compare_randomized.py.
    let spectrum = [5.999584740714539, 5.834366446446844];
    close(
        &format!("{INPUT}{MATRIX}{src}"),
        &[
            spectrum[0],
            spectrum[1],
            spectrum[0],
            spectrum[1],
            2.2475162727374496,
            1.7969541594119063,
            50.187968381438125,
            32.08247929626777,
            0.0,
            0.0,
            0.0,
        ],
    );
}

#[test]
fn width_limit_uses_the_exact_path_and_zero_svd_keeps_dimensions() {
    let src = r#"my exact = m.singular_values
my fit = m.run_random_svd 2
my d = m.random_singular_values 2
my z = sparse_matrix 6 5 [] [] []
my f = run_random_svd(oversample=0,1,z)
my ds = random_singular_values(oversample=0,1,z)
(same_pair d [exact[0],exact[1]],same_pair fit.d d)
(f.d,ds,builtin::length f.u,builtin::length f.v)
same_pair (m.run_random_pca 2).variance (run_pca(rank=just 2,m)).variance"#;
    assert_eq!(
        roots(&format!("{INPUT}{SAME}{MATRIX}{src}")),
        ["(true, true)", "([0.0], [0.0], 6, 5)", "true"]
    );
}

#[test]
fn tied_directions_keep_their_energy_after_rescaling() {
    let src = r#"my probe x =
    my m = sparse_matrix 8 4 [0,1,2,3,4,5,6,7] [0,0,1,1,2,2,3,3] [x,-x,x,-x,x,-x,x,-x]
    my p = run_random_pca(oversample=1,iterations=1,seed=719,2,m)
    my f = run_random_svd(oversample=1,iterations=2,seed=576,1,m)
    [p.sdev[0]/x,p.variance[0],p.variance[1],f.d[0]/x]
my a = probe 1.0e300
my b = probe 1.0e-300
a[0]
a[1]
a[2]
a[3]
b[0]
b[1]
b[2]
b[3]"#;
    let row = [(2.0_f64 / 7.0).sqrt(), 25.0, 25.0, 2.0_f64.sqrt()];
    close(&format!("{INPUT}{src}"), &row.repeat(2));
}

#[test]
fn feature_selection_and_both_orientations_preserve_annotations() {
    let src = r#"my a = annotated_random_pca(remove_var=just 0.25,oversample=0,iterations=1,seed=49,2,features,samples,m.sparse_transpose)
my b = random_pca_source(transposed=true,remove_var=just 0.25,oversample=0,iterations=1,seed=49,2,m)
my pred = a.project_source ["N","M","L"] (m.sparse_transpose.sparse_take_rows [2,1,0])
my same i j =
    my d = pred[i][j]-a.rotated[i][j]
    d*d < 1.0e-24
(a.kept,a.xvars,a.components)
(a.metadata,a.feature_data,same_pair a.variance b.variance)
(same 0 1,same 5 0,same 7 1)
(m.sparse_transpose.random_pca_source 2).kept"#;
    assert_eq!(
        roots(&format!("{INPUT}{SAME}{MATRIX}{LABELS}{src}")),
        [
            r#"([0, 1, 2], ["L", "M", "N"], ["PC1", "PC2"])"#,
            r#"([["id"], ["a"], ["b"], ["c"], ["d"], ["e"], ["f"], ["g"], ["h"]], [["id"], ["L"], ["M"], ["N"]], true)"#,
            "(true, true, true)",
            "[0, 1, 2, 3]",
        ]
    );
}

#[test]
fn random_assay_reads_only_the_requested_layer() {
    let src = r#"use std::bioc::*
use std::bioc::views::*
my view = source_experiment features samples m.sparse_transpose
my broken = delayed 4 8: \i j -> builtin::abort "unused"
my v = view.add_source broken
my e = experiment features samples m.sparse_transpose.realize
my fit x = random_assay_pca(oversample=1,iterations=1,seed=4,2,0,x)
my a = fit v
my b = fit e
(a.yvars,b.xvars,same_pair a.variance b.variance)
same_pair (v.random_assay_pca 2 0).variance (e.random_assay_pca 2 0).variance"#;
    assert_eq!(
        roots(&format!("{INPUT}{SAME}{MATRIX}{LABELS}{src}")),
        [
            r#"(["a", "b", "c", "d", "e", "f", "g", "h"], ["L", "M", "N", "P"], true)"#,
            "true",
        ]
    );
}

#[test]
fn bad_settings_fail_before_the_first_read_even_if_fitting_would_be_exact() {
    for (expr, msg) in [
        ("run_random_svd(0,m)", "decomposition rank"),
        ("random_singular_values(oversample=-1,1,m)", "oversampling"),
        ("run_random_pca(iterations=-1,1,m)", "iteration count"),
        ("run_random_pca(seed=0,1,m)", "seed outside"),
        (
            "random_pca_source(seed=2147483647,remove_var=just 0.2,1,m)",
            "seed outside",
        ),
        (
            "random_pca_source(remove_var=just 0.75,2,m)",
            "decomposition rank",
        ),
        (
            "run_random_pca(1,sparse_matrix 1 3 [] [] [])",
            "two samples",
        ),
        (
            "run_random_pca(oversample=0,1,sparse_matrix 4 3 [] [] [])",
            "no variation",
        ),
    ] {
        let src = format!(
            "{INPUT}use std::bioc::pcatools::*\nmy m = delayed 4 5: \\i j -> builtin::abort \"read\"\n{expr}"
        );
        let error = execute(&src, &mut Vec::new());
        assert!(
            matches!(&error,Err(RunError::Abort(m)) if m.contains(msg)),
            "{expr}: {error:?}"
        );
    }
}
