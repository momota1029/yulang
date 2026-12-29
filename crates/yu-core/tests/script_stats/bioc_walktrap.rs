//! Walk probabilities, adjacent Ward merges and cuts of a disconnected graph.
use super::{RunError, close, execute, roots};

const GRAPH: &str = r#"use std::bioc::graphs::*
use std::bioc::sparse::*
use std::bioc::communities::*
use std::bioc::walktrap::*
my g = knn_graph [[1,2],[0,2],[0,1,3],[4,5],[3,5],[3,4],[]]
"#;

#[test]
fn repeated_starts_keep_their_order_zero_steps_and_isolated_vertices_are_point_masses() {
    let src = r#"my path = knn_graph [[1],[2],[],[]]
(path.walk_probabilities 0 [3,1,1]).realize
(path.walk_probabilities 1 [0,3,0]).realize
my none = path.walk_probabilities 2 []
(none.rows,none.cols,none.nnzero)
my empty = (sparse_matrix 0 0 [] [] []).walktrap
(empty.membership,empty.sizes,empty.scores)
my isolated = (sparse_matrix 3 3 [] [] []).walktrap
(isolated.membership,isolated.merges,isolated.score)"#;
    assert_eq!(
        roots(&format!("{GRAPH}{src}")),
        [
            "[[0.0, 0.0, 0.0, 1.0], [0.0, 1.0, 0.0, 0.0], [0.0, 1.0, 0.0, 0.0]]",
            "[[0.5, 0.5, 0.0, 0.0], [0.0, 0.0, 0.0, 1.0], [0.5, 0.5, 0.0, 0.0]]",
            "(0, 4, 0)",
            "([], [], [0.0])",
            "([0, 1, 2], 0, 0.0)"
        ]
    );
}

#[test]
fn merges_stop_at_connected_components_and_can_be_scored_again_without_more_walks() {
    let src = r#"my fit = g.walktrap
my t = fit.tree
(fit.membership,fit.sizes,fit.merges)
(t.left,t.right)
t.walktrap_cut 2
t.walktrap_cut 4
(t.best_walktrap 0.0).sizes
(t.best_walktrap 9.0).sizes
(g.walktrap_sweep 4 [9.0,0.0,1.0]).map: \c -> c.merges"#;
    assert_eq!(
        roots(&format!("{GRAPH}{src}")),
        [
            "([0, 0, 0, 1, 1, 1, 2], [3, 3, 1], 4)",
            "([0, 4, 7, 3, 9], [1, 5, 2, 8, 10])",
            "[0, 0, 0, 0, 0, 0, 1]",
            "[0, 0, 0, 1, 2, 2, 3]",
            "[6, 1]",
            "[1, 1, 1, 1, 1, 1, 1]",
            "[0, 5, 4]"
        ]
    );
}

#[test]
fn full_loop_strength_counts_twice_in_the_incidence_count_and_once_in_the_column() {
    let src = r#"my weighted = sparsify [[4.0,2.0],[2.0,0.0]]
my p = (weighted.walk_probabilities 1 [0,1]).realize
p[0][0]
p[0][1]
p[1][0]
p[1][1]
my high = sparsify [[1.0e308,5.0e307],[5.0e307,0.0]]
(high.walk_probabilities 1 [0]).realize[0][0]
my result = g.walktrap
result.score
g.modularity result.membership"#;
    close(
        &format!("{GRAPH}{src}"),
        &[0.75, 0.25, 0.5, 0.5, 0.75, 5.0 / 14.0, 5.0 / 14.0],
    );
}

#[test]
fn graph_passes_and_invalid_merge_histories_are_checked() {
    let setup = r#"my t = g.walktrap_merges 2
my bad = walktrap_tree {size:3,steps:2,left:[0,0],right:[1,2],costs:[1.0,2.0],
    internal:[0.0,0.5,1.0],expected:[0.2,0.7,1.0]}
"#;
    for (call, reason) in [
        ("g.walk_probabilities 0 [7]", "index out of bounds"),
        ("g.walk_probabilities (-1) [1]", "negative walk length"),
        ("g.walktrap_steps 0", "positive walk length"),
        ("g.walktrap_at (-0.1) 4", "invalid graph resolution"),
        ("(directed_knn_graph [[1],[]]).walktrap", "symmetric graph"),
        ("t.walktrap_cut 1", "unattainable"),
        ("t.walktrap_cut 8", "unattainable"),
        ("bad.best_walktrap 1.0", "invalid walk tree child"),
    ] {
        let result = execute(&format!("{GRAPH}{setup}{call}"), &mut Vec::new());
        assert!(
            matches!(&result, Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}\n{result:?}"
        );
    }
}
