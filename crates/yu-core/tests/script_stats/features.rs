use super::{RunError, close, execute, roots};

#[test]
fn group_indices_restore_interleaved_rows_and_duplicate_values() {
    let source = r#"use std::stats::*
use std::stats::methods::*
use std::stats::series::*
my keys = ["y","x","y","y","x"]
my g = [2,3,2,8,5].group_by keys
g.indices
g.sizes
g.mean.values
g.broadcast median
g.transform cumsum
g.rank
g.center
g.summary.psd[1]"#;
    assert_eq!(
        roots(source),
        [
            "[[0, 2, 3], [1, 4]]",
            "[3, 2]",
            "[4.0, 4.0]",
            "[2.0, 4.0, 2.0, 2.0, 4.0]",
            "[2.0, 3.0, 4.0, 12.0, 8.0]",
            "[1.5, 1.0, 1.5, 3.0, 2.0]",
            "[-2.0, -1.0, -2.0, 4.0, 1.0]",
            "1.0"
        ]
    );
}

#[test]
fn repeated_cuts_and_polynomial_terms_keep_their_positions() {
    let source = r#"use std::stats::methods::*
my x = [0,1,2,3,4]
x.bucketize [1,2,2,4]
x.bucketize_right [1,2,2,4]
my rows = [[2,3]]
my map = rows.polynomial_map 3
map.terms
map.transform rows
map.reconstruct rows
rows.interaction_features 3"#;
    assert_eq!(
        roots(source),
        [
            "[0, 1, 3, 3, 4]",
            "[0, 0, 1, 3, 3]",
            "[[0], [1], [0, 0], [0, 1], [1, 1], [0, 0, 0], [0, 0, 1], [0, 1, 1], [1, 1, 1]]",
            "[[2.0, 3.0, 4.0, 6.0, 9.0, 8.0, 12.0, 18.0, 27.0]]",
            "[[2.0, 3.0]]",
            "[[2.0, 3.0, 6.0]]"
        ]
    );
}

#[test]
fn a_user_step_composes_without_learning_from_test_rows() {
    let source = r#"use std::stats::methods::*
use std::stats::features::*
my scale = [[1,7],[5,7]].minmax_scaler
my expand = feature_map 2 3 (\x -> [x[0],x[1],2*x[1]]) (\x -> [x[0],x[1]])
my pipe = scale.chain_steps expand
my test = [[9,8],[0,6]]
scale.scales
pipe.transform test
pipe.reconstruct test"#;
    assert_eq!(
        roots(source),
        [
            "[4.0, 1.0]",
            "[[2.0, 1.0, 2.0], [-0.25, -1.0, -2.0]]",
            "[[9.0, 8.0], [0.0, 6.0]]"
        ]
    );
}

#[test]
fn pipeline_method_resolves_the_intermediate_width_without_another_call() {
    // Project the two standardized test rows onto the first two right
    // singular vectors of the training matrix and undo the scaling.
    // Test the reconstruction, which is independent of eigenvector signs.
    close(
        r#"use std::stats::features::*
use std::stats::methods::*
my train = [[1,3,1],[2,2,5],[4,7,3],[8,1,7],[9,7,2],[8,9,5]]
my test = [[4,6,3],[6,5,4]]
my pipeline = train.fit_pipeline z_scaler (pca_transform 2)
my scores = pipeline.transform test
my back = pipeline.inverse_transform scores
pipeline.inputs
pipeline.outputs
back[0][0]
back[0][1]
back[0][2]
back[1][0]
back[1][1]
back[1][2]"#,
        &[
            3.0,
            2.0,
            4.491334531397381,
            5.560157056769832,
            2.7116661693272563,
            5.902516942265759,
            5.087266886996441,
            4.057206773931126,
        ],
    );
}

#[test]
fn truncated_pca_is_a_projection_and_row_norms_do_not_square_large_inputs() {
    close(
        r#"use std::stats::methods::*
my fit = [[1,2],[1,4],[7,2],[7,4]].pca
my first = fit.truncate_pca 1
my rows = first.reconstruct [[2,5]]
my twice = first.reconstruct rows
fit.retained_components 0.85
first.explained_ratio[0]
rows[0][0]
rows[0][1]
twice[0][0]
twice[0][1]
[[3e300,4e300],[0,0]].normalize_rows[0][0]"#,
        &[1.0, 0.9, 2.0, 3.0, 2.0, 3.0, 0.6],
    );
}

#[test]
fn shape_failures_are_checked_before_scatter_and_between_fitted_steps() {
    for (call, reason) in [
        (
            "([1,2,3].group_by [\"x\",\"y\",\"x\"]).transform (\\v -> [])",
            "unequal column lengths",
        ),
        ("[1].bucketize [2,1]", "unsorted"),
        ("[[1]].polynomial_features 0", "degree"),
        ("[[1],[2]].pca_transform 2", "component count"),
        (
            "([[1]].z_scaler.chain_steps [[2,3]].z_scaler).outputs",
            "incompatible feature steps",
        ),
        (
            "[[1,2]].minmax_scaler.transform [[4]]",
            "wrong feature count",
        ),
        (
            "(feature_map 1 1 (\\x -> [1,2]) (\\x -> x)).transform [[0]]",
            "wrong feature count",
        ),
    ] {
        let source = format!("use std::stats::methods::*\nuse std::stats::features::*\n{call}");
        let r = execute(&source, &mut Vec::new());
        assert!(
            matches!(&r,Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}: {r:?}"
        );
    }
}

#[test]
fn factor_wraps_collisions_and_preserves_summary_levels_and_group_order() {
    // With five keys the initial slots of A, L and W are all 10 modulo 11.
    let source = r#"use std::stats::group::*
my keys = ["A","L","A","W","L"]
my f = factor keys
f.levels
f.codes
my g = group_by keys [5.0,10.0,1.0,3.0,2.0]
g.indices
my d = g.summary
d.mean
d.psd
d.min
d.q1
d.median
d.q3
d.max
(factor ["","港","港",""]).codes
(factor []).levels
(group_indices []).indices"#;
    assert_eq!(
        roots(source),
        [
            r#"["A", "L", "W"]"#,
            "[0, 1, 0, 2, 1]",
            "[[0, 2], [1, 4], [3]]",
            "[3.0, 6.0, 3.0]",
            "[2.0, 4.0, 0.0]",
            "[1.0, 2.0, 3.0]",
            "[2.0, 4.0, 3.0]",
            "[3.0, 6.0, 3.0]",
            "[4.0, 8.0, 3.0]",
            "[5.0, 10.0, 3.0]",
            "[0, 1, 1, 0]",
            "[]",
            "[]"
        ]
    );
}
