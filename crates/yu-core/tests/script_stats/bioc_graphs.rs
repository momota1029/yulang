//! Sparse adjacency from neighbor indices or points.
use super::{RunError, close, execute, roots};

const USE: &str = r#"use std::bioc::graphs::*
use std::bioc::neighbors::*
use std::bioc::sparse::*
"#;

#[test]
fn shared_neighbors_include_self_and_keep_a_last_rank_link() {
    let source = r#"my ids = [[1],[0],[1],[2],[5],[4]]
my rank = ids.snn_graph
my counts = ids.snn_graph_by snn_number
my jaccard = ids.snn_graph_by snn_jaccard
rank.sparse_value 0 2
rank.sparse_value 2 0
rank.sparse_value 1 2
rank.sparse_value 1 3
counts.sparse_value 0 1
counts.sparse_value 0 2
jaccard.sparse_value 0 1
jaccard.sparse_value 0 2
jaccard.sparse_value 2 2"#;
    close(
        &format!("{USE}{source}"),
        &[1e-6, 1e-6, 0.5, 0.0, 2.0, 1.0, 1.0, 1.0 / 3.0, 0.0],
    );
}

#[test]
fn directions_mutual_links_and_isolated_vertices_survive_conversion() {
    let source = r#"my a = [[0.0],[1.0],[2.0],[7.0]]
my ids = (a.find_neighbors 1.0).index
my d = directed_knn_graph [[1],[0],[1],[]]
d.row_nonzeros
d.col_nonzeros
ids.knn_graph.row_sums
my g = a.make_knn_graph 0
g.rows
g.col_ptr
my weight s = if s.count > 1: 2.5 else: 0.0
my selected = snn_graph_by weight [[1],[0],[1],[2],[5],[4]]
selected.row_sums
my no_call s = builtin::abort "no shared positions"
(a.make_snn_graph_by no_call 0).nnzero
ids"#;
    assert_eq!(
        roots(&format!("{USE}{source}")),
        [
            "[1, 1, 1, 0]",
            "[1, 2, 0, 0]",
            "[1.0, 2.0, 1.0, 0.0]",
            "4",
            "[0, 0, 0, 0, 0]",
            "[2.5, 2.5, 0.0, 0.0, 2.5, 2.5]",
            "0",
            "[[1], [0, 2], [1], []]",
        ]
    );
}

#[test]
fn invalid_lists_and_invalid_weights_are_rejected() {
    for (expr, reason) in [
        ("knn_graph [[1,1],[0]]", "repeated neighbor"),
        ("snn_graph [[0],[0]]", "self in neighbor list"),
        ("snn_graph [[1,2],[0],[0,1]]", "equal neighborhood sizes"),
        ("directed_knn_graph [[2],[0]]", "index out of bounds"),
        ("knn_graph [[-1],[]]", "index out of bounds"),
        (
            "snn_graph_by (\\s -> -1.0) [[1],[0]]",
            "invalid graph weight",
        ),
        (
            "snn_graph_by (\\s -> 1.0/0.0) [[1],[0]]",
            "invalid graph weight",
        ),
    ] {
        let result = execute(&format!("{USE}({expr}).nnzero"), &mut Vec::new());
        assert!(
            matches!(&result, Err(RunError::Abort(s)) if s.contains(reason)),
            "{expr}: {result:?}"
        );
    }
}
