//! Signed symmetric Jacobi eigensystems.
use super::{RunError, close, execute, roots};

const USE: &str = r#"use std::stats::spectral::*
my x = [[1.0,2.0],[2.0,1.0]]
"#;

#[test]
fn signed_spectrum_preserves_order_and_exposes_reusable_axes() {
    let code = r#"use std::stats::methods::*
my f = x.symmetric_eigen
(f.values,x.symmetric_eigenvalues)
(f.sweeps,f.eigen_rank 0.34)
(f.axes[0][0] > 0.0,f.axes[1][0] > 0.0)
my z = symmetric_eigen [[0.0,0.0],[0.0,0.0]]
(z.sweeps,z.eigen_rank 0.0,z.axes)
z.eigen_solve 0.0 [3.0,-7.0]
(symmetric_eigen [[-7.0]]).reconstruct_symmetric"#;
    assert_eq!(
        roots(&format!("{USE}{code}")),
        [
            "([3.0, -1.0], [3.0, -1.0])",
            "(1, 1)",
            "(true, true)",
            "(0, 0, [[1.0, 0.0], [0.0, 1.0]])",
            "[0.0, 0.0]",
            "[[-7.0]]",
        ]
    );
}

#[test]
fn reconstruct_transform_and_solve_include_singular_minimum_norm_solution() {
    let code = r#"my f = symmetric_eigen x
my a = reconstruct_symmetric f
my positive v = if v > 0.0: v else: 0.0
my psd = f.eigen_transform positive
my squared = eigen_transform (\v -> v*v) f
a[0][1]
psd[0][0]
psd[0][1]
squared[0][0]
squared[1][0]
my s = symmetric_eigen [[1.0,1.0],[1.0,1.0]]
my y = eigen_solve 1.0e-12 [1.0,3.0] s
y[0]
y[1]
my b = f.eigen_solve 0.0 [1.0,-1.0]
b[0]
b[1]"#;
    close(
        &format!("{USE}{code}"),
        &[2.0, 1.5, 1.5, 5.0, 4.0, 1.0, 1.0, -1.0, 1.0],
    );
}

#[test]
fn tiny_spectra_extreme_rhs_and_separate_scales_stay_representable() {
    let code = r#"my tiny = 5.0e-324
my f = symmetric_eigen [[0.0,tiny],[tiny,0.0]]
f.reconstruct_symmetric[0][1]/tiny
(f.eigen_solve 0.0 [tiny,0.0])[1]
f.eigen_rank 0.6
my t = symmetric_eigen [[1.0e308,5.0e307],[5.0e307,1.0e308]]
(t.eigen_solve 0.0 [1.7e308,1.7e308])[0]
my b = symmetric_eigen [[1.0e300,0.0,0.0],[0.0,1.0e-300,2.0e-300],[0.0,2.0e-300,1.0e-300]]
b.values[0]/1.0e300
b.values[1]/1.0e-300
b.values[2]/1.0e-300
b.eigen_rank 0.0
b.eigen_rank 1.0e-12
my u = symmetric_eigenvalues [[-1.6e308,1.0e307],[1.0e307,1.6e308]]
u[0]/1.0e308"#;
    close(
        &format!("{USE}{code}"),
        &[
            1.0,
            1.0,
            2.0,
            17.0 / 15.0,
            1.0,
            3.0,
            -1.0,
            3.0,
            1.0,
            2.57_f64.sqrt(),
        ],
    );
}

#[test]
fn reject_bad_shapes_nonfinite_inputs_and_invalid_cutoffs() {
    for (call, reason) in [
        ("symmetric_eigen []", "empty table"),
        ("symmetric_eigen [[1.0,2.0]]", "square symmetric"),
        (
            "symmetric_eigenvalues [[1.0,1.0],[2.0,3.0]]",
            "symmetric matrix",
        ),
        ("symmetric_eigenvalues [[1.0/0.0]]", "finite values"),
        (
            "eigen_rank (-1.0) (symmetric_eigen x)",
            "invalid spectral tolerance",
        ),
        (
            "eigen_solve 0.0 [1.0] (symmetric_eigen x)",
            "unequal column lengths",
        ),
        (
            "eigen_transform (\\v -> v/0.0) (symmetric_eigen x)",
            "finite values",
        ),
    ] {
        let result = execute(&format!("{USE}{call}"), &mut Vec::new());
        assert!(
            matches!(&result, Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}\n{result:?}"
        );
    }
}
