use super::{RunError, close, execute};

#[test]
fn natural_splines_interpolate_knots_and_continue_linearly() {
    close(
        r#"use std::stats::methods::*
my basis = [0,2,3,7].natural_spline
my knots = basis.basis_rows [0,2,3,7]
knots[0].sum
knots[1][0]
knots[2][1]
knots[3][2]
my edges = basis.basis_derivatives 2 [-1,0,7,8]
edges[0].sum
edges[1].sum
edges[2].sum
edges[3].sum
my slopes = basis.basis_derivatives 1 [-1,0,7,8]
slopes[0][0]-slopes[1][0]
slopes[2][1]-slopes[3][1]
my m = basis.curve_regression [0,1,2,3,4,5,6,7] [0,2,2,3,6,4,7,8]
(m.predict_one [2])-m.fitted_pairs.fitted[2]
(m.predict [10])[0]-(m.predict [9])[0]-(m.slope 10)
(m.slope_interval 0.95 [9]).estimate[0]-(m.slope 9)"#,
        &[0., 1., 1., 1., 0., 0., 0., 0., 0., 0., 0., 0., 0.],
    );
}

#[test]
fn bspline_partition_and_orthonormal_columns_survive_training_reuse() {
    close(
        r#"use std::stats::methods::*
my knots = [1,3,6,10]
my full = [0,1,3,9,10,11].bspline_weights 3 knots
full[0].sum
full[1][0]
full[2].sum
full[4][5]
full[5].sum
my x = [1,2,2,3,4,5,6,8,9,10]
my b = x.orthogonal_poly 3
my design = b.basis_rows x
my g = design.crossprod
g[0][0]
g[2][2]
g[0][1]
g[0][2]
my step = (knots.bspline_basis 3).basis_step
(step.reconstruct [[0],[10],[12]])[2][0]"#,
        &[1., 1., 1., 1., 1., 1., 1., 0., 0., 12.],
    );
}

#[test]
fn invalid_bases_do_not_shift_tied_knots_or_recycle_columns() {
    for (call, reason) in [
        ("(orthogonal_poly 3 [1,1,2,3]).width", "distinct predictors"),
        ("(bspline_df 3 2 [0,1,2,3]).width", "insufficient basis"),
        ("(natural_spline_df 2 [1,1,1,4]).width", "strictly increase"),
        ("(natural_spline [1,0]).breaks", "strictly increase"),
        ("bspline_weights 0 [1,2] [1]", "positive spline degree"),
        (
            "basis_derivatives (-1) (natural_spline [0,1]) [0.5]",
            "negative derivative",
        ),
    ] {
        let src = format!("use std::stats::splines::*\n{call}");
        let result = execute(&src, &mut Vec::new());
        assert!(
            matches!(&result, Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}: {result:?}"
        );
    }
}
