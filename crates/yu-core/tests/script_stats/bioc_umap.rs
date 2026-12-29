//! Smooth k-NN memberships, spectral starts and fixed-reference layouts.
use super::{RunError, close, execute, roots};

const DATA: &str = r#"use std::bioc::neighbors::*
use std::bioc::umap::*
use std::bioc::communities::*
use std::bioc::sparse::*
use std::stats::distance::*
my x = [[0.0],[1.0],[3.0],[4.0],[8.0]]
"#;

#[test]
fn self_counts_in_k_but_only_reciprocal_links_survive_intersection() {
    let body = r#"my a = x.umap_graph 2
my b = x.umap_graph_by 1 0 2
my c = (x.find_knn 1).umap_graph_neighbors_by 1 0.5
a.links.index
a.graph.nnzero
b.graph.nnzero
a.graph.weak_components.sizes
b.graph.weak_components.sizes
c.graph.sparse_value 3 4
c.graph.sparse_value 4 3
c.graph.sparse_value 2 3
c.graph.sparse_value 2 2
my d = (with_metric manhattan x).umap_graph_distances 2
d.graph.values == a.graph.values
d.graph.row_index == a.graph.row_index"#;
    assert_eq!(
        roots(&format!("{DATA}{body}")),
        [
            "[[1], [0], [3], [2], [3]]",
            "6",
            "4",
            "[2, 3]",
            "[2, 2, 1]",
            "0.5",
            "0.5",
            "1.0",
            "0.0",
            "true",
            "true",
        ]
    );
}

#[test]
fn duplicate_points_keep_unit_weights_and_a_positive_neighbor_sets_rho() {
    let body = r#"my y = [[0.0],[0.0],[0.0],[1.0],[3.0]]
my d = y.umap_graph 4
d.links.index[0]
d.links.rho
d.links.weights[0]
d.links.mass[0]
my z = [[0.0],[0.0],[0.0]]
my flat = z.umap_graph 3
flat.links.sigma
flat.graph.nnzero
flat.graph.values"#;
    assert_eq!(
        roots(&format!("{DATA}{body}")),
        [
            "[1, 2, 3]",
            "[1.0, 1.0, 1.0, 1.0, 2.0]",
            "[1.0, 1.0, 1.0]",
            "3.0",
            "[0.0, 0.0, 0.0]",
            "6",
            "[1.0, 1.0, 1.0, 1.0, 1.0, 1.0]",
        ]
    );
}

#[test]
fn calibration_respects_distance_units_and_fractional_connectivity() {
    let body = r#"my small = [[0.0],[1.0e-260],[3.0e-260],[4.0e-260],[8.0e-260]]
my large = [[0.0],[1.0e260],[3.0e260],[4.0e260],[8.0e260]]
my a = small.umap_graph_by 1.5 1.0 4
my b = large.umap_graph_by 1.5 1.0 4
a.links.rho[0]/1.0e-260
b.links.rho[0]/1.0e260
a.links.mass[0]
b.links.mass[0]
(a.links.sigma[0]/1.0e-260)/(b.links.sigma[0]/1.0e260)
my c = fit_umap_curve 0.1 1.0
my d = fit_umap_curve 0.2 2.0
c.umap_similarity 0.0
c.umap_similarity 1.0 - d.umap_similarity 2.0
c.b-d.b"#;
    close(&format!("{DATA}{body}"), &[2., 2., 2., 2., 1., 1., 0., 0.]);
}

#[test]
fn a_projection_uses_frozen_training_points_and_a_separate_random_stream() {
    let body = r#"my network = x.umap_graph 2
my p = umap_options(negative_sample_rate=2,0.1)
my z = network.umap_from p 101 0 x
my extra = [[0.1],[5.0]]
my links = x.query_knn 2 extra
my a = z.project_umap 21 3 extra x
my b = z.project_umap_neighbors 21 3 links
my f = network.umap_from p 101 2 x
z.umap_barycenters links
(z.project_umap_neighbors 1 0 links).coordinates
a.coordinates == b.coordinates
a.seed == b.seed
[a.updates,a.draws,f.updates,f.draws]
z.coordinates == x
z.seed
f.coordinates == (network.umap_from p 101 2 x).coordinates"#;
    assert_eq!(
        roots(&format!("{DATA}{body}")),
        [
            "[[0.5], [3.5]]",
            "[[0.5], [3.5]]",
            "true",
            "true",
            "[12, 24, 12, 24]",
            "true",
            "101",
            "true",
        ]
    );
}

#[test]
fn spectral_start_checks_both_the_operator_and_the_retained_axes() {
    let body = r#"my y = [[1,0],[2,0.25],[3,-2],[4,3],[5,2],[6,1],[7,0.5],[8,0]]
my g = y.umap_graph 4
my axes = g.umap_spectral 2
my sketch = g.umap_spectral_approx 5 3 2
axes.values[0]
axes.values[1]
axes.residuals[0]
axes.residuals[1]
sketch.values[0]
sketch.residuals[1]"#;
    close(
        &format!("{DATA}{body}"),
        &[
            0.19036985132538264,
            0.6666247909605891,
            0.,
            0.,
            0.19036985132538264,
            0.,
        ],
    );
}

#[test]
fn sparse_start_excludes_the_degree_mode_before_any_power_steps() {
    // On a ring the normalized zero mode is constant. The seven sampled
    // columns span only part of its eleven-dimensional complement.
    let body = r#"use std::stats::*
my links = neighbor_result {
    index:[..(0..<12).map: \i -> [builtin::int_mod(i+11,12),builtin::int_mod(i+1,12)]],
    distance:[..(0..<12).map: \_ -> [1.0,1.0]],nsubjects:12}
my graph = links.umap_graph_neighbors
my v = graph.umap_spectral_approx 11 0 2
my center j = sum: v.coordinates.map: \p -> p[j]
(center 0)*(center 0) < 1.0e-20
(center 1)*(center 1) < 1.0e-20
v.residuals[0] > 1.0e-3
v.coordinates == (graph.umap_spectral_approx 11 0 2).coordinates"#;
    assert_eq!(roots(&format!("{DATA}{body}")), ["true"; 4]);
}

#[test]
fn bad_neighbors_plans_and_dimensions_abort() {
    let setup = r#"my bad = neighbor_result {index:[[2,1],[0,2],[0,1]],distance:[[2,1],[1,1],[1,1]],nsubjects:3}
my uneven = neighbor_result {index:[[1],[0,2],[0]],distance:[[1],[1,2],[2]],nsubjects:3}
my g = x.umap_graph 2
my plan = umap_plan {curve:umap_curve {a:1.0,b:1.0},learning_rate:1.0,negative_sample_rate:2,repulsion:1.0}
"#;
    for (call, reason) in [
        ("bad.umap_graph_neighbors", "unsorted neighbors"),
        ("uneven.umap_graph_neighbors", "unequal neighbor counts"),
        ("x.umap_graph 1", "including self"),
        ("x.umap_graph 6", "including self"),
        ("x.umap_graph_by (-0.5) 0.5 3", "connectivity"),
        ("x.umap_graph_by 1.0 1.1 3", "probability"),
        ("fit_umap_curve 1.1 1.0", "min_dist outside"),
        ("g.umap_spectral 1", "connected graph"),
        ("g.umap_query_links (x.query_knn 1 x)", "query width"),
        ("g.umap_seeded plan 0 2 5", "seed outside"),
        ("g.umap_seeded plan 1 0 5", "dimensions"),
        ("g.umap_from plan 1 2 [[1.0]]", "coordinate count"),
        ("g.umap_from plan 1 (-1) x", "epoch count"),
    ] {
        let result = execute(&format!("{DATA}{setup}{call}"), &mut Vec::new());
        assert!(
            matches!(&result, Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}\n{result:?}"
        );
    }
}
