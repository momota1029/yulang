//! Affine products and projections on compressed and delayed inputs.
use super::{RunError, close, execute, roots};

const INPUT: &str = "use std::bioc::sparse::*\nuse std::bioc::delayed::*\nuse std::bioc::scaled::*\nuse std::bioc::products::*\n";

#[test]
fn transformed_products_match_both_directions_without_changing_input() {
    let src = r#"my m = sparse_matrix 4 2 [1,3,0,1] [0,0,1,1] [2.0,6.0,-4.0,8.0]
my t = column_scale [2.0,1.0] [2.0,0.5]
my a = m.column_products t
my b = column_products t m.as_delayed
my v = [1.0,0.25]
my w = [1.0,-2.0,3.0,0.0]
(a.matvec v,a.crossprod w)
(operator_matvec v b,operator_crossprod w b)
m.values"#;
    let pair = "([-3.5, 3.5, -1.5, 1.5], [-4.0, -44.0])";
    assert_eq!(
        roots(&format!("{INPUT}{src}")),
        [pair, pair, "[2.0, 6.0, -4.0, 8.0]"]
    );
}

#[test]
fn observe_small_centered_residuals_in_the_presence_of_a_large_implicit_value() {
    let src = r#"my fit = fit_column_scale(scale=false,sparsify [[1.0e16],[10000000000000002.0]])
my x = sparse_matrix 3 1 [0,2] [0,0] [1.0e16,10000000000000002.0]
my op = column_products fit x
my y = op.matvec [1.0]
y[0]
y[1]
y[2]
(op.crossprod [0.0,0.0,1.0])[0]
(op.crossprod [2.0,0.0,1.0])[0]"#;
    close(&format!("{INPUT}{src}"), &[-1.0, -1.0e16, 1.0, 1.0, -1.0]);
}

#[test]
fn recover_when_only_the_shared_baseline_or_weight_sum_overflows() {
    let src = r#"my t = column_scale [1.0e308,1.0e308] [1.0,1.0]
my m = sparsify [[1.0e308,0.0],[0.0,1.0e308]]
my y = (column_products t m).matvec [1.0,1.0]
my z = column_products (column_scale [1.0] [2.0]) (sparsify [[1.0],[0.0]])
y[0]
y[1]
(z.crossprod [1.0e308,1.0e308])[0]"#;
    close(&format!("{INPUT}{src}"), &[-1.0e308, -1.0e308, -5.0e307]);
}

#[test]
fn absent_axes_keep_the_other_dimension() {
    let src = r#"my t = column_scale [1.0,2.0] [1.0,1.0]
my a = column_products t (sparse_matrix 0 2 [] [] [])
my b = column_products (column_scale [] []) (sparse_matrix 2 0 [] [] [])
(a.matvec [1.0,0.0],a.crossprod [])
(b.matvec [],b.crossprod [0.0,1.0])"#;
    assert_eq!(
        roots(&format!("{INPUT}{src}")),
        ["([], [0.0, 0.0])", "([0.0, 0.0], [])"]
    );
}

#[test]
fn project_columns_selected_by_id_and_preserve_empty_new_samples() {
    let src = r#"use std::bioc::pcatools::*
my m = sparsify [[-1.0,1.0,0.0,0.0],[0.0,0.0,-2.0,2.0]]
my rows = [["code","unit"],["u","m"],["v","s"]]
my cols = [["id"],["N"],["S"],["E"],["W"]]
my fit = annotated_pca(rank=just 1,rows,cols,m)
my next = sparsify [[5.0,-1.0],[3.0,0.0],[0.0,1.0]]
fit.project_source ["v","u","w"] next
fit.project_source ["v","u"] (sparse_matrix 2 0 [] [] [])"#;
    assert_eq!(roots(&format!("{INPUT}{src}")), ["[[5.0], [-1.0]]", "[]"]);
}

#[test]
fn reject_invalid_dimensions_before_accessing_delayed_input() {
    for (expr, message) in [
        (
            "(column_products (column_scale [] []) m).rows",
            "number of columns",
        ),
        ("op.matvec [1.0]", "vector length"),
        ("op.crossprod [1.0,2.0]", "vector length"),
    ] {
        let code = format!(
            "{INPUT}my m = delayed 3 2 (\\i j -> builtin::abort \"read\")\nmy t = column_scale [0.0,1.0] [1.0,1.0]\nmy op = column_products t m\n{expr}"
        );
        let err = execute(&code, &mut Vec::new());
        assert!(
            matches!(&err,Err(RunError::Abort(msg)) if msg.contains(message)),
            "{expr}: {err:?}"
        );
    }
}

#[test]
fn center_and_restore_when_only_the_unscaled_difference_would_overflow() {
    let src = r#"use std::bioc::singular::*
my x = [[1.4e308],[-1.4e308],[-1.4e308],[-1.4e308]]
my m = delayed_rows x
my t = fit_column_scale(m)
my z = t.apply_columns m
my y = t.restore_columns z
t.centers[0]
t.scales[0]
z.read 0 0
z.read 1 0
y.read 0 0
y.read 1 0
(run_pca(scale=true,m)).sdev[0]
(run_pca(scale=true,sparsify x)).sdev[0]"#;
    close(
        &format!("{INPUT}{src}"),
        &[-7.0e307, 1.4e308, 1.5, -0.5, 1.4e308, -1.4e308, 1.0, 1.0],
    );
}

#[test]
fn sparse_scale_counts_missing_zeros_in_the_same_units_as_huge_residuals() {
    let src = r#"use std::bioc::singular::*
my m = sparse_matrix 5 1 [0,1,2,3] [0,0,0,0] [1.4e308,-1.4e308,-1.4e308,-1.4e308]
my t = fit_column_scale(m)
my op = column_products t m
my y = op.matvec [1.0]
t.centers[0]
t.scales[0]
y[0]
y[1]
y[4]
(op.crossprod y)[0]
(run_pca(scale=true,m)).sdev[0]"#;
    // After dividing the input by 1.4e308 the mean is -0.4 and the
    // centered sum of squares is 3.2, with four degrees of freedom.
    let s = 0.8_f64.sqrt();
    close(
        &format!("{INPUT}{src}"),
        &[-5.6e307, 1.4e308 * s, 1.4 / s, -0.6 / s, 0.4 / s, 4.0, 1.0],
    );
}
