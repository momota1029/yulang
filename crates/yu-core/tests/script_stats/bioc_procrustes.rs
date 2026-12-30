//! Isometric and similarity fits for maps with the same row identities.
use super::{RunError, execute, roots};

const POINTS: &str = r#"use std::bioc::procrustes::*
my x = [[0.0,0],[1.0,0],[0.0,1],[1.0,1],[2.0,2]]
my target = [[10.0,18],[10.0,20],[12.0,18],[12.0,20],[19.0,22]]
"#;

#[test]
fn markers_fix_the_alignment_but_do_not_hide_held_out_residuals() {
    let src = r#"my f = x.procrustes_at [3,0,1,2] target
my w = x.weighted_procrustes [3.0,3,3,3,0] target
f.coordinates
f.residuals
f.rotation
// The independent square roots can move a perfect score by two ulps.
((f.scale-2.0).abs < 5e-16, (f.correlation-1.0).abs < 3e-16, f.disparity.abs < 5e-16, f.rmse)
f.apply_procrustes [[3.0,2]]
f.weights == w.weights
f.coordinates == w.coordinates
(x.procrustes target).rmse > f.rmse
(x.weighted_rigid_procrustes [1.0,1,1,1,0] target).scale"#;
    assert_eq!(
        roots(&format!("{POINTS}{src}")),
        [
            "[[10.0, 18.0], [10.0, 20.0], [12.0, 18.0], [12.0, 20.0], [14.0, 22.0]]",
            "[0.0, 0.0, 0.0, 0.0, 5.0]",
            "[[0.0, 1.0], [1.0, 0.0]]",
            "(true, true, true, 0.0)",
            "[[14.0, 24.0]]",
            "true",
            "true",
            "true",
            "1.0"
        ]
    );
}

#[test]
fn a_zero_cross_product_and_a_rank_deficient_map_have_finite_solutions() {
    let src = r#"use std::bioc::procrustes::*
my x = [[1.0,0],[-1.0,0],[0.0,1],[0.0,-1]]
my y = [[1.0,0],[1.0,0],[-1.0,0],[-1.0,0]]
my z = x.procrustes y
[z.scale,z.correlation,z.disparity,z.rmse]
x.procrustes_correlation y
my line = [[1.0,0],[2.0,0],[3.0,0]]
my post = [[0.0,2],[0.0,4],[0.0,6]]
my f = line.procrustes post
f.rmse < 1.0e-13
// The unconstrained axis can have either sign.
f.rotation[1][0]*f.rotation[1][0] > 0.99999999999
(x.rigid_procrustes y).scale"#;
    assert_eq!(
        roots(src),
        ["[0.0, 0.0, 1.0, 1.0]", "0.0", "true", "true", "1.0"]
    );
}

#[test]
fn midpoint_and_grid_steps_handle_unrepresentable_centroids_and_displacements() {
    let src = r#"use std::bioc::procrustes::*
my x = [[-1.7e308],[1.7e308],[1.7e308]]
my y = [[-1.0],[1.0],[1.0]]
(x.procrustes y).rmse < 1.0e-14
(y.procrustes x).rmse < 1.0e294
my u = [[1.0e16,0.0],[1.0000000000000002e16,0.0],[1.0e16,2],[1.0000000000000002e16,2]]
my t = [[0.0,0.0],[1.0,0.0],[0.0,1.0],[1.0,1.0]]
my fit = u.procrustes t
((fit.scale-0.5).abs < 2e-16, fit.rmse.abs < 2e-16)
builtin::length fit.coordinates
(0..<4).map: \i ->
    my p = fit.coordinates[i]
    (builtin::length p, (p[0]-t[i][0]).abs < 2e-16, (p[1]-t[i][1]).abs < 2e-16)"#;
    assert_eq!(
        roots(src),
        [
            "true",
            "true",
            "(true, true)",
            "4",
            "[(2, true, true), (2, true, true), (2, true, true), (2, true, true)]"
        ]
    );
}

#[test]
fn permutation_ties_count_and_seeded_chunks_resume_the_draw_sequence() {
    let src = r#"my orders = [[0,1,2,3,4],[0,2,1,3,4],[3,0,1,2,4],[4,3,2,1,0]]

my nulls = x.procrustes_permutations orders target
[nulls.extreme,builtin::length nulls.permutations]
nulls.p_value == 0.6
my all = x.procrustes_test 17 8 target
my first = x.procrustes_test 17 3 target
my rest = case first.seed:
    just seed -> x.procrustes_test seed 5 target
    nil -> builtin::abort "need seed"
[all.extreme,rest.extreme]
rest.seed
all.seed == rest.seed
all.permutations == [..first.permutations,..rest.permutations]"#;
    assert_eq!(
        roots(&format!("{POINTS}{src}")),
        [
            "[2, 4]",
            "true",
            "[0, 0]",
            "opt::just 452598075",
            "true",
            "true"
        ]
    );
}

#[test]
fn reject_invalid_reference_anchor_and_permutation_shapes() {
    for (call, reason) in [
        ("x.procrustes [[1.0]]", "unmatched Procrustes"),
        ("x.procrustes_at [1,1] target", "repeated Procrustes"),
        ("x.procrustes_at [0,5] target", "out of bounds"),
        ("x.procrustes_at [0] target", "no variation"),
        (
            "(x.procrustes target).apply_procrustes [[0.0]]",
            "wrong Procrustes axes",
        ),
        (
            "x.weighted_procrustes [0.5] target",
            "number of Procrustes weights",
        ),
        (
            "x.weighted_procrustes [1.0,1,1,1,-1] target",
            "negative weight",
        ),
        (
            "x.procrustes_permutations [[1,1,2,3,4]] target",
            "repeated permutation",
        ),
        (
            "x.procrustes_permutations [[1,2]] target",
            "permutation size",
        ),
        ("x.procrustes_test 71 0 target", "empty permutation"),
        ("x.procrustes_test 0 1 target", "seed outside"),
    ] {
        let result = execute(&format!("{POINTS}{call}"), &mut Vec::new());
        assert!(
            matches!(&result, Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}\n{result:?}"
        );
    }
}
