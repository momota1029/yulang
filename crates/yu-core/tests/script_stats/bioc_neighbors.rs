//! Exact row searches, including equal coordinates and held-out points.
use super::{RunError, close, execute, roots};

const USE: &str = r#"use std::bioc::neighbors::*
use std::bioc::delayed::*
use std::bioc::sparse::*
use std::stats::distance::*
"#;

#[test]
fn duplicates_keep_their_position_and_the_radius_includes_its_boundary() {
    let source = r#"my a = [[0.0],[1.0],[-1.0],[1.0],[4.0]]
my b = [[-1.0],[1.0],[1.0]]
my x = (sparsify a).build_index
my z = x.find_knn 2
z.index
z.distance
(x.find_knn_at 2 [4,0,4]).index
x.find_distance 2
(x.query_knn 1 a).index
(x.find_neighbors 1.0).index
x.count_neighbors 1.0
(a.query_neighbors 0.0 b).index
x.count_query_neighbors 0.0 b
my pairs = x.find_mutual_nn 2 1 b
pairs.first
pairs.second
x.points"#;
    assert_eq!(
        roots(&format!("{USE}{source}")),
        [
            "[[1, 2], [3, 0], [0, 1], [1, 0], [1, 3]]",
            "[[1.0, 1.0], [0.0, 1.0], [1.0, 2.0], [0.0, 1.0], [3.0, 3.0]]",
            "[[1, 3], [1, 2], [1, 3]]",
            "[1.0, 1.0, 2.0, 1.0, 3.0]",
            "[[0], [1], [2], [1], [4]]",
            "[[1, 2, 3], [3, 0], [0], [1, 0], []]",
            "[3, 2, 1, 2, 0]",
            "[[2], [1, 3], [1, 3]]",
            "[1, 2, 2]",
            "[0, 1, 2, 3]",
            "[0, 1, 0, 1]",
            "[[0.0], [1.0], [-1.0], [1.0], [4.0]]",
        ]
    );
}

#[test]
fn variable_bounds_preserve_unmatched_points_and_query_order() {
    let source = r#"my x = [[0.0],[1.0],[3.0],[5.0]].build_index
my q = [[4.0],[7.0],[4.0]]
my radii = [1.0,1.0,0.0]
my h = (x.query_neighbors_each radii q).neighbor_hits
h.queries
h.subjects
h.subject_counts
h.query_counts
x.count_query_neighbors_each radii q
x.count_neighbors_each [1.0,2.0,2.0,0.0]
(x.find_neighbors_each [0.0,0.0,0.0,0.0]).neighbor_hits.subject_counts"#;
    assert_eq!(
        roots(&format!("{USE}{source}")),
        [
            "[0, 0]",
            "[2, 3]",
            "[0, 0, 1, 1]",
            "[2, 0, 0]",
            "[2, 0, 0]",
            "[1, 2, 2, 0]",
            "[0, 0, 0, 0]",
        ]
    );
}

#[test]
fn k_is_bounded_before_allocating_and_empty_queries_are_allowed() {
    let source = r#"my none = delayed 0 1 (\i j -> builtin::abort "unexpected query")
my a = [[2.0]]
my x = [[0.0],[1.0],[-1.0]]
my fail left right = builtin::abort "unexpected distance"
my y = x.build_index_by fail
(a.find_knn 3).distance
(x.find_knn 9007199254740995).index
(y.find_knn 0).index
(y.query_knn 0 a).index
(y.find_knn_at 2 []).index
(y.query_neighbors 4.0 none).index
y.query_distance 3 none
(a.query_knn 9007199254740995 x).distance
(a.find_mutual_nn 0 1 x).first"#;
    assert_eq!(
        roots(&format!("{USE}{source}")),
        [
            "[[]]",
            "[[1, 2], [0, 2], [0, 1]]",
            "[[], [], []]",
            "[[]]",
            "[]",
            "[]",
            "[]",
            "[[2.0], [1.0], [3.0]]",
            "[]"
        ]
    );
}

#[test]
fn metric_callbacks_and_cosine_rows_use_scaled_finite_arithmetic() {
    let source = r#"my a:array (array float) = [[3.0e200,4.0e200],[0.0,0.0],[0.0,2.0e-200]]
my b = [[0.0,0.0]]
my x = a.cosine_index
my dist = x.find_knn 2
dist.distance[0][0]
dist.distance[0][1]
(a.query_distance 2 b)[0]
(a.query_distance 3 b)[0]
((a.build_index_by manhattan).query_distance 3 b)[0]
my f q ref = chebyshev q ref
((a.build_index_by f).query_distance 3 b)[0]"#;
    close(
        &format!("{USE}{source}"),
        &[0.4_f64.sqrt(), 1.0, 2e-200, 5e200, 7e200, 4e200],
    );
}

#[test]
fn kd_search_revisits_the_opposite_side_for_tied_distances_and_closed_radii() {
    // The pivot and the first visited half have larger row IDs. Pruning
    // at equality would lose both the first IDs and exact boundary hits.
    let source = r#"my a = (0..<9).map: \i -> [0.0,0.0]
my idx = a.kd_index
my q = [[0.0,0.0],[1.0,0.0]]
(idx.query_knn 2 q).index
(idx.find_knn_at 2 [0,7,0]).index
(idx.query_neighbors 1.0 q).index
idx.count_query_neighbors_each [0.0,1.0] q
idx.find_distance 8
idx.count_neighbors 0.0
my pairs = idx.find_mutual_nn 2 1 q
pairs.first
pairs.second
((sparsify a).cosine_kd_index.query_knn 1 q).distance"#;
    assert_eq!(
        roots(&format!("{USE}{source}")),
        [
            "[[0, 1], [0, 1]]",
            "[[1, 2], [0, 1], [1, 2]]",
            "[[0, 1, 2, 3, 4, 5, 6, 7, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8]]",
            "[9, 9]",
            "[0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0]",
            "[8, 8, 8, 8, 8, 8, 8, 8, 8]",
            "[0, 1]",
            "[0, 0]",
            "[[0.0], [1.0]]",
        ]
    );
}

#[test]
fn invalid_dimensions_indices_ranks_or_metrics_stop_before_selection() {
    let setup = format!("{USE}my a = [[0.0],[1.0]]\n");
    for (expr, reason) in [
        ("a.find_knn (-1)", "negative neighbor count"),
        ("a.find_knn_at 1 [2]", "index out of bounds"),
        ("a.query_distance 0 a", "neighbor rank out of bounds"),
        ("a.find_distance 2", "neighbor rank out of bounds"),
        ("a.query_knn 1 [[0.0,1.0]]", "neighbor dimensions"),
        ("a.find_mutual_nn 1 1 [[1.0,2.0]]", "neighbor dimensions"),
        ("[[1.0],[1.0,2.0]].build_index.points", "ragged matrix"),
        (
            "(delayed 0 2 (\\i j -> 0.0)).build_index.points",
            "empty neighbor",
        ),
        ("[[1.0/0.0]].build_index.points", "nonfinite matrix entry"),
        ("a.query_knn 1 [[0.0/0.0]]", "nonfinite matrix entry"),
        ("a.find_neighbors (-1.0)", "nonnegative distance"),
        ("a.query_neighbors_each [2.0] a", "wrong number of radii"),
        ("a.count_neighbors_each [-1.0,1.0]", "nonnegative distance"),
        ("a.count_neighbors (0.0/0.0)", "nonnegative distance"),
        (
            "(a.build_index_by (\\x y -> -1.0)).find_knn 1",
            "nonnegative distance",
        ),
    ] {
        let result = execute(&format!("{setup}{expr}"), &mut Vec::new());
        assert!(
            matches!(&result, Err(RunError::Abort(s)) if s.contains(reason)),
            "{expr}: {result:?}"
        );
    }
}
