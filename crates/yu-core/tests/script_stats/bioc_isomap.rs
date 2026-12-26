//! Weighted neighbors, shortest paths, landmark placement and projection.
use super::{RunError, close, execute, roots};

const DATA: &str = r#"use std::bioc::isomap::*
use std::bioc::manifold::*
use std::bioc::neighbors::*
use std::stats::distance::*
my x = [[0.0],[0.0],[1.0],[3.0],[6.0]]
my near = x.find_neighbors 3.1
"#;

#[test]
fn asymmetric_and_zero_length_edges_share_a_heap_with_decreased_keys() {
    let body = r#"my t = neighbor_result {
    index:[[1,2,3],[4],[1],[2],[1]],distance:[[9,4,1],[6],[0],[1],[3]],nsubjects:5}
t.geodesic_components.sizes
t.geodesic_distances
(t.geodesic_distances_at [4,0,4])[2]
case t.geodesic_path 0 4:
    just path -> path.vertices
    nil -> []
case t.geodesic_path 4 4:
    just path -> path.vertices
    nil -> []
(precomputed t.geodesic_distances).point_count"#;
    assert_eq!(
        roots(&format!("{DATA}{body}")),
        [
            "[5]",
            concat!(
                "[[0.0, 2.0, 2.0, 1.0, 5.0], [2.0, 0.0, 0.0, 1.0, 3.0], ",
                "[2.0, 0.0, 0.0, 1.0, 3.0], [1.0, 1.0, 1.0, 0.0, 4.0], ",
                "[5.0, 3.0, 3.0, 4.0, 0.0]]"
            ),
            "[5.0, 3.0, 3.0, 4.0, 0.0]",
            "[0, 3, 2, 1, 4]",
            "[4]",
            "5",
        ]
    );
}

#[test]
fn disconnects_are_visible_and_shortest_routes_stay_in_their_component() {
    let body = r#"my t = x.find_neighbors 1.0
t.geodesic_components.membership
t.geodesic_components.sizes
t.geodesic_path 0 4
case t.geodesic_path 1 2:
    just p -> p.distance
    nil -> -1.0
(t.geodesic_distances_at [])
((with_metric euclidean x).find_knn_distances 2).index
((with_metric euclidean x).find_knn_distances 10).index[0]"#;
    assert_eq!(
        roots(&format!("{DATA}{body}")),
        [
            "[0, 0, 0, 1, 2]",
            "[3, 1, 1]",
            "opt::nil",
            "1.0",
            "[]",
            "[[1, 2], [0, 2], [0, 1], [2, 0], [3, 2]]",
            "[1, 2, 3, 4]",
        ]
    );
}

#[test]
fn anchors_cover_the_graph_and_projection_keeps_anchor_order() {
    let body = r#"my f = near.farthest_isomap_neighbors 0 3 2
f.cover.landmarks
f.cover.radii
f.cover.nearest
f.cover.distances
f.geodesics[1]
f.axes.dimensions
my g = x.landmark_isomap 3 [4,0,3] 2
g.isomap_distances_to (x.query_knn 2 [[4.0],[2.0],[4.0]])
g.cover.landmarks"#;
    assert_eq!(
        roots(&format!("{DATA}{body}")),
        [
            "[0, 4, 3]",
            "[6.0, 3.0, 1.0]",
            "[0, 0, 0, 3, 4]",
            "[0.0, 0.0, 1.0, 0.0, 0.0]",
            "[6.0, 6.0, 5.0, 3.0, 0.0]",
            "1",
            "[[2.0, 4.0, 1.0], [4.0, 2.0, 1.0], [2.0, 4.0, 1.0]]",
            "[4, 0, 3]",
        ]
    );
}

#[test]
fn a_bent_path_unfolds_and_projection_leaves_training_positions_fixed() {
    let body = r#"my road = [[0.0,0.0],[0.0,1.0],[1.0,1.0],[1.0,2.0],[2.0,2.0]]
my t = road.find_neighbors 1.01
my f = t.isomap_neighbors 2
my g = t.landmark_isomap_neighbors [4,0] 1
my z = g.project_isomap 2 [[0.0,0.5],[1.5,2.0]] road
euclidean f.coordinates[0] f.coordinates[4]
euclidean g.coordinates[1] g.coordinates[3]
euclidean z[0] z[1]
euclidean z[0] g.coordinates[0]
euclidean z[1] g.coordinates[4]
f.axes.stress
euclidean f.coordinates[0] f.coordinates[4]"#;
    close(&format!("{DATA}{body}"), &[4., 2., 3., 0.5, 0.5, 0., 4.]);
}

#[test]
fn invalid_graphs_or_attachments_cannot_silently_change_geometry() {
    let setup = r#"my isolated = x.find_neighbors 1.0
my f = near.isomap_neighbors 2
my bad = neighbor_result {index:[[0]],distance:[[0.0]],nsubjects:1}
"#;
    for (call, reason) in [
        ("bad.geodesic_distances", "self in neighbor list"),
        ("isolated.geodesic_distances", "disconnected graph"),
        ("isolated.isomap_neighbors 1", "disconnected graph"),
        ("near.geodesic_path 0 5", "index out of bounds"),
        ("near.geodesic_distances_at [-1]", "index out of bounds"),
        ("near.landmark_isomap_neighbors [1,1] 1", "repeated Isomap"),
        ("near.landmark_isomap_neighbors [0] 1", "Isomap landmarks"),
        ("near.farthest_isomap_neighbors 0 2 2", "axis count"),
        ("f.project_isomap_neighbors bad", "reference size"),
        ("f.project_isomap 0 [[0.0]] x", "no links"),
    ] {
        let result = execute(&format!("{DATA}{setup}{call}"), &mut Vec::new());
        assert!(
            matches!(&result, Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}\n{result:?}"
        );
    }
}
