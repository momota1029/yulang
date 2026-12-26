//! Ordered vertices, sparse contractions and scores evaluated on the original graph.
use super::{RunError, close, execute, roots};

const USE: &str = r#"use std::bioc::*
use std::bioc::graphs::*
use std::bioc::communities::*
use std::bioc::sparse::*
"#;

#[test]
fn weak_connectivity_ignores_orientation_and_keeps_isolates_in_vertex_order() {
    let src = r#"my g = directed_knn_graph [[],[4],[0],[],[2],[],[5]]
my part = g.weak_components
part.membership
part.sizes
my labels = [9007199254740993,-4,9007199254740992,-4]
my codes = cluster_groups labels
(codes.levels,codes.sizes,codes.codes)
my x = summarized ["a"] ["four","one","three","two"] [[4.0,1.0,3.0,2.0]]
my table = cluster_annotations ["one","two","three","four"] labels
(x.annotate_samples table).sample_annotations"#;
    assert_eq!(
        roots(&format!("{USE}{src}")),
        [
            "[0, 0, 0, 1, 0, 2, 2]",
            "[4, 1, 2]",
            "([9007199254740993, -4, 9007199254740992], [1, 2, 1], [0, 1, 2, 1])",
            r#"[["id", "cluster"], ["four", "-4"], ["one", "9007199254740993"], ["three", "9007199254740992"], ["two", "-4"]]"#,
        ]
    );
}

#[test]
fn every_level_on_a_ring_projects_back_to_the_original_twelve_vertices() {
    let src = r#"my ids = (0..<12).map: \i -> [builtin::int_mod (i+1) 12]
my g = ids.knn_graph
my part = g.louvain
part.levels[1]
part.membership
part.sizes
my h = g.cluster_graph part.levels[1]
(h.rows,h.row_sums,h.sparse_value 2 2,h.sparse_value 2 3)
(g.modularity part.membership == part.score)
(h.modularity [0,0,1,1,2,2] == part.score)
(part.scores[0] < part.scores[1] and part.scores[1] < part.scores[2])"#;
    assert_eq!(
        roots(&format!("{USE}{src}")),
        [
            "[0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5]",
            "[0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2]",
            "[4, 4, 4]",
            "(6, [4.0, 4.0, 4.0, 4.0, 4.0, 4.0], 2.0, 1.0)",
            "true",
            "true",
            "true",
        ]
    );
}

#[test]
fn weighted_modularity_counts_both_orientations_and_does_not_overflow_during_scaling() {
    let src = r#"my g = sparsify [[0.0,2,0,0],[2.0,0,1,0],[0.0,1,0,3],[0.0,0,3,0]]
my labels = [9,9,-3,-3]
my collapsed = g.cluster_graph labels
collapsed.sparse_value 0 0
collapsed.sparse_value 1 1
collapsed.sparse_value 0 1
g.modularity labels
g.modularity_at 0.0 labels
collapsed.modularity_at 2.0 [0,1]
my h = sparse_matrix 4 4 [1,0,3,2] [0,1,2,3] [1.0e308,1.0e308,1.0e308,1.0e308]
h.louvain.score
h.modularity labels"#;
    // Total adjacency 12, internal 10, volumes 5 and 7.
    close(
        &format!("{USE}{src}"),
        &[4.0, 6.0, 1.0, 23.0 / 72.0, 5.0 / 6.0, -7.0 / 36.0, 0.5, 0.5],
    );
}

#[test]
fn independent_resolutions_preserve_input_order_and_ties_prefer_staying_put() {
    let src = r#"my g = knn_graph [[1],[0],[3],[2]]
my sweep = g.louvain_sweep [4.0,1.0,0.0,1.0]
sweep.map: \p -> p.membership
sweep.map: \p -> p.score
(g.louvain_at 1.0).community_table ["b","a","d","c"]
my empty = knn_graph []
(empty.louvain.sizes,empty.modularity [],(empty.cluster_graph []).col_ptr)
my alone = (knn_graph [[],[],[]]).louvain
(alone.membership,alone.sizes,alone.scores)"#;
    assert_eq!(
        roots(&format!("{USE}{src}")),
        [
            "[[0, 1, 2, 3], [0, 0, 1, 1], [0, 0, 1, 1], [0, 0, 1, 1]]",
            "[-1.0, 0.5, 1.0, 0.5]",
            r#"[["id", "cluster"], ["b", "0"], ["a", "0"], ["d", "1"], ["c", "1"]]"#,
            "([], 0.0, [0])",
            "([0, 1, 2], [1, 1, 1], [0.0])",
        ]
    );
}

#[test]
fn a_requested_cut_can_include_a_nonedge_or_a_negative_gain() {
    let src = r#"my g = knn_graph [[1,2],[0,2],[0,1,3],[4,5],[3,5],[3,4],[]]
my labels = [6,-1,-1,4,4,4,3]
(g.merge_communities 3 labels).membership
(g.merge_communities 2 labels).membership
(g.merge_communities_at 0.0 2 labels).membership
my one = g.merge_communities 1 labels
(one.membership,one.score)
((knn_graph [[],[],[]]).merge_communities 2 [1,2,3]).sizes"#;
    assert_eq!(
        roots(&format!("{USE}{src}")),
        [
            "[0, 0, 0, 1, 1, 1, 2]",
            "[0, 0, 0, 1, 1, 1, 0]",
            "[0, 0, 0, 0, 0, 0, 1]",
            "([0, 0, 0, 0, 0, 0, 0], 0.0)",
            "[2, 1]",
        ]
    );
}

#[test]
fn graph_requirements_are_checked_before_an_invalid_partition_can_be_scored() {
    for (expr, reason) in [
        ("(sparsify [[1.0,0]]).louvain", "square graph"),
        ("(directed_knn_graph [[1],[]]).louvain", "symmetric graph"),
        (
            "(sparsify [[0.0,2],[1.0,0]]).modularity [0,1]",
            "symmetric graph",
        ),
        (
            "(sparsify [[0.0,-1],[-1.0,0]]).weak_components",
            "negative graph weight",
        ),
        ("(knn_graph [[1],[0]]).modularity [1]", "cluster labels"),
        ("(knn_graph [[1],[0]]).louvain_at (-1.0)", "resolution"),
        ("(knn_graph [[],[]]).louvain_at (1.0/0.0)", "resolution"),
        (
            "(knn_graph [[1],[0]]).merge_communities 3 [0,1]",
            "target cluster count",
        ),
        (
            "cluster_annotations [\"x\",\"x\"] [0,1]",
            "duplicate identifier",
        ),
        (
            "(compressed_matrix {rows:1,cols:1,col_ptr:[0,2],row_index:[0],values:[2.0]}).louvain",
            "column pointers",
        ),
    ] {
        let result = execute(&format!("{USE}{expr}"), &mut Vec::new());
        assert!(
            matches!(&result, Err(RunError::Abort(s)) if s.contains(reason)),
            "{expr}: {result:?}"
        );
    }
}
