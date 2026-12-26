//! Sparse attractions and planar tree repulsion have separate controls.
use super::{RunError, close, execute, roots};

const DATA: &str = r#"use std::bioc::barnes_hut::*
use std::bioc::tsne::*
use std::bioc::neighbors::*
use std::bioc::sparse::*
use std::stats::*
my x = [[0.0],[1.0],[2.0],[3.0],[4.0]]
my y = [[0.0,0.0],[0.0,0.2],[0.2,-0.1],[-0.5,-0.4],[1.0,0.1]]
"#;

#[test]
fn a_single_leaf_can_contain_every_point_and_excludes_self() {
    let body = r#"my flat = [[2.0,2.0],[2.0,2.0],[2.0,2.0]]
my f = flat.barnes_hut_forces 0.5
f.cells
f.terms
f.normalizer
f.repulsion
my line = [[0.0,0.0],[0,0],[1,0],[4,0],[5,0]]
my full = line.barnes_hut_forces 0
my approx = line.barnes_hut_forces 0.5
[full.cells,full.terms,approx.cells,approx.terms]
full.repulsion[0] == full.repulsion[1]"#;
    assert_eq!(
        roots(&format!("{DATA}{body}")),
        [
            "1",
            "3",
            "6.0",
            "[[0.0, 0.0], [0.0, 0.0], [0.0, 0.0]]",
            "[7, 17, 7, 12]",
            "true"
        ]
    );
}

#[test]
fn a_rounded_separator_and_an_unbalanced_chain_still_make_progress() {
    let body = r#"my near = [[1.0,1.0],[1.0000000000000002,1.0],[1.0000000000000004,1.0]]
my chain = [[0.0,1.0],[1.0e-300,1.0],[1.0e-200,1.0],[1.0e-100,1.0],[1.0,1.0]]
my a = near.barnes_hut_forces 0
my b = chain.barnes_hut_forces 0
[a.cells,a.terms,b.cells,b.terms]
b.normalizer"#;
    assert_eq!(roots(&format!("{DATA}{body}")), ["[5, 6, 9, 20]", "16.0"]);
}

#[test]
fn full_neighborhoods_and_zero_angle_recover_the_dense_model() {
    let body = r#"my p = x.bh_probabilities 2.5 4
my q = x.tsne_probabilities 2.5
my a = p.bh_tsne_objective 0.0 y
my b = q.tsne_objective y
my plan = tsne_options(learning_rate=0.5,exaggeration=2.0,3)
my f = p.bh_tsne_from plan 0.0 4 y
my g = q.tsne_from plan 4 y
sum p.joint.values
a.estimated_cost-b.cost
a.gradient[0][0]-b.gradient[0][0]
a.gradient[4][1]-b.gradient[4][1]
f.estimated_cost-g.cost
f.coordinates[1][1]-g.coordinates[1][1]"#;
    close(&format!("{DATA}{body}"), &[1., 0., 0., 0., 0., 0.]);
}

#[test]
fn seeded_and_precomputed_paths_reuse_the_same_update_state() {
    let body = r#"my ref = x.kd_index
my links = ref.find_knn 2
my p = links.bh_probabilities_neighbors 1.75
my plan = tsne_options(learning_rate=0.4,exaggeration=2.0,3)
my f = p.bh_tsne_seeded plan 0.5 12 7
my b = (p.bh_tsne_seeded plan 0.5 12 2).resume_bh_tsne 5
my from = links.bh_tsne_neighbors 17 1.75 0.5 8
my whole = ref.bh_tsne 17 1.75 2 0.5 8
p.joint.nnzero
f.coordinates == b.coordinates
f.velocity == b.velocity
f.seed == b.seed
whole.coordinates == from.coordinates
b.iterations"#;
    assert_eq!(
        roots(&format!("{DATA}{body}")),
        ["12", "true", "true", "true", "true", "7"]
    );
}

#[test]
fn validate_angle_support_and_coordinates() {
    for (call, reason) in [
        ("x.barnes_hut_forces 0.0", "2D points"),
        ("y.barnes_hut_forces (-0.1)", "probability"),
        ("y.barnes_hut_forces 1.1", "probability"),
        ("x.bh_probabilities 2.5 2", "perplexity"),
        ("x.bh_probabilities 1.0 0", "empty neighbor"),
        (
            "(x.bh_probabilities 2 3).bh_tsne_objective 0.2 [[1,2],[3,4]]",
            "unmatched",
        ),
        (
            "[[1.0e300,0.0],[-1.0e300,0.0]].barnes_hut_forces 0.5",
            "overflow",
        ),
    ] {
        let result = execute(&format!("{DATA}{call}"), &mut Vec::new());
        assert!(
            matches!(&result, Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}\n{result:?}"
        );
    }
}
