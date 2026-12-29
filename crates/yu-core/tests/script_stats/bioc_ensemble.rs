//! Cluster overlap graphs, one vote per observation per partition, and two-stage fits.
use super::{RunError, execute, roots};

const USE: &str = r#"use std::bioc::ensemble::*
use std::bioc::bluster::*
use std::bioc::communities::*
use std::bioc::sparse::*
use std::bioc::delayed::*
my a = [8,8,8,9,9,9]
my b = [9,9,10,8,8,8]
my z = [5,5,5,10,10,4]
"#;

#[test]
fn equal_labels_in_different_partitions_get_different_vertices() {
    let code = r#"my $calls = 0
my weight count left right =
    &calls += 1
    link_jaccard count left right
my g = [a,b,z].link_clusterings_by weight
(g.offsets,g.partition,g.levels,g.sizes)
g.vertices
($calls,g.counts.nnzero,g.weights.nnzero)
g.weights.weak_components.membership
my v = g.cluster_consensus
(v.labels,v.counts)
my solo = [a].link_clusterings
(solo.weights.nnzero,solo.cluster_consensus.counts)"#;
    assert_eq!(
        roots(&format!("{USE}{code}")),
        [
            "([0, 2, 5, 8], [0, 0, 1, 1, 1, 2, 2, 2], [8, 9, 9, 10, 8, 5, 10, 4], [3, 3, 2, 1, 3, 3, 2, 1])",
            "[[0, 0, 0, 1, 1, 1], [2, 2, 3, 4, 4, 4], [5, 5, 5, 6, 6, 7]]",
            "(10, 20, 20)",
            "[0, 1, 0, 0, 1, 0, 1, 1]",
            "([opt::just 0, opt::just 0, opt::just 0, opt::just 1, opt::just 1, opt::just 1], [3, 3, 3, 3, 3, 3])",
            "(0, [1, 1, 1, 1, 1, 1])",
        ]
    );
}

#[test]
fn ties_have_no_winner_and_minus_one_is_an_ordinary_label() {
    let code = r#"my p = [0,0,1,1]
my q = [7,8,8,8]
my g = [p,q].link_clusterings
my v = g.cluster_votes [-1,10,-1,10]
(v.labels,v.counts,v.support)
my h = [p,q,[7,7,2,2],[8,8,2,8]].link_clusterings
my w = h.cluster_votes [-1,10,-1,10,-1,10,-1,10]
(w.labels,w.counts,w.support)
my t = h.cluster_votes [1,2,3,4,5,6,7,8]
(t.labels,t.counts)"#;
    assert_eq!(
        roots(&format!("{USE}{code}")),
        [
            "([opt::just -1, opt::nil, opt::just 10, opt::just 10], [2, 1, 2, 2], [1.0, 0.5, 1.0, 1.0])",
            "([opt::just -1, opt::just -1, opt::just 10, opt::just 10], [4, 3, 4, 3], [1.0, 0.75, 1.0, 0.75])",
            "([opt::nil, opt::nil, opt::nil, opt::nil], [1, 1, 1, 1])",
        ]
    );
}

#[test]
fn singleton_intersections_only_need_one_entry_per_observation_and_pair() {
    let code = r#"my x = [..(0..<512)]
my y = x.map: \i -> 511-i
my z = [x,y,x].link_clusterings_by link_larger
(z.weights.rows,z.weights.cols,z.weights.nnzero)
(z.counts.col_ptr[512],z.counts.col_ptr[1024],z.counts.col_ptr[1536])
builtin::length z.weights.weak_components.sizes"#;
    assert_eq!(
        roots(&format!("{USE}{code}")),
        ["(1536, 1536, 3072)", "(1024, 2048, 3072)", "512"]
    );
}

#[test]
fn two_stages_read_a_delayed_source_once_and_return_in_observation_order() {
    let code = r#"my $reads = 0
my read i j =
    &reads += 1
    1.0*(i+10*j)
my x = delayed 6 2 read
my first rows = rows.map: \r -> if r[0] < 2.0: 7 else if r[0] == 3.0: 7 else if r[0] < 5.0: -1 else: 9
my second centers = centers.map: \r -> if r[0] < 4.0: -2 else: 15
my g = x.two_step_clusters first second
($reads,g.first,g.levels,g.sizes)
(g.second,g.labels)
my h = x.recluster_centers [7,8,7,8,10,10] second
($reads,h.centers,h.labels)
my huge = [[1.0e308],[-1.0e308],[1.0e308],[1.0e308]]
(huge.recluster_centers [1,1,0,0] second).labels"#;
    assert_eq!(
        roots(&format!("{USE}{code}")),
        [
            "(12, [7, 7, -1, 7, -1, 9], [7, -1, 9], [3, 2, 1])",
            "([-2, -2, 15], [-2, -2, -2, -2, -2, 15])",
            "(24, [[1.0, 11.0], [2.0, 12.0], [4.5, 14.5]], [-2, -2, -2, -2, 15, 15])",
            "[-2, -2, 15, 15]",
        ]
    );
}

#[test]
fn inconsistent_partitions_and_invalid_weights_stop_before_voting() {
    for (call, reason) in [
        ("link_clusterings []", "no clusterings"),
        ("link_clusterings [[]]", "empty clustering"),
        ("link_clusterings [a,[1]]", "wrong number of cluster labels"),
        (
            "([a,b].link_clusterings).cluster_votes [1,2]",
            "wrong number of cluster labels",
        ),
        (
            "link_clusterings_by (\\c x y -> 0.0) [a,b]",
            "invalid cluster link",
        ),
        (
            "link_clusterings_by (\\c x y -> 1.0/0.0) [a,b]",
            "invalid cluster link",
        ),
        (
            "two_step_clusters (\\x -> [1]) (\\x -> [1]) [[0.0],[1.0]]",
            "wrong number of cluster labels",
        ),
        (
            "recluster_centers [1,2] (\\x -> [1]) [[0.0],[1.0]]",
            "wrong number of cluster labels",
        ),
    ] {
        let result = execute(&format!("{USE}{call}"), &mut Vec::new());
        assert!(
            matches!(&result, Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}\n{result:?}"
        );
    }
}

#[test]
fn heatmap_ids_and_values_move_together_on_both_axes() {
    let code = r#"use std::stats::cluster::*
my ids = ["A","B","C","D"]
my fields = ["M","N","E"]
my x = [[2.0,7,1],[7.0,1,8],[3.0,8,2],[8.0,2,9]]
my auto = x.cluster_matrix ids fields
(auto.row_ids,auto.col_ids,auto.values.realize)
my both = (sparsify x).cluster_matrix_by diana hclust_average ids fields
(both.row_order,both.col_order,both.values.realize)
my r = diana x
my c = hclust_average [[0.0],[5.0],[1.0]]
(x.order_by_trees r c ids fields).values.realize
(x.order_rows_by_tree r ids fields).values.realize
(x.order_cols_by_tree c ids fields).values.realize
([[10.0]].cluster_matrix ["X"] ["T"]).values.realize"#;
    assert_eq!(
        roots(&format!("{USE}{code}")),
        [
            r#"(["A", "C", "B", "D"], ["N", "M", "E"], [[7.0, 2.0, 1.0], [8.0, 3.0, 2.0], [1.0, 7.0, 8.0], [2.0, 8.0, 9.0]])"#,
            "([0, 2, 1, 3], [1, 0, 2], [[7.0, 2.0, 1.0], [8.0, 3.0, 2.0], [1.0, 7.0, 8.0], [2.0, 8.0, 9.0]])",
            "[[7.0, 2.0, 1.0], [8.0, 3.0, 2.0], [1.0, 7.0, 8.0], [2.0, 8.0, 9.0]]",
            "[[2.0, 7.0, 1.0], [3.0, 8.0, 2.0], [7.0, 1.0, 8.0], [8.0, 2.0, 9.0]]",
            "[[7.0, 2.0, 1.0], [1.0, 7.0, 8.0], [8.0, 3.0, 2.0], [2.0, 8.0, 9.0]]",
            "[[10.0]]",
        ]
    );
}

#[test]
fn supplied_trees_select_lazily_while_fitted_trees_share_one_pass() {
    let code = r#"use std::stats::cluster::*
my $reads = 0
my read i j =
    &reads += 1
    1.0*(10*i+j)
my x = delayed 4 3 read
my ids = ["A","B","C","D"]
my fields = ["M","N","E"]
my row = diana [[0.0],[7.0],[1.0],[8.0]]
my col = hclust_average [[0.0],[5.0],[1.0]]
my given = x.order_by_trees row col ids fields
$reads
given.values.matrix_region 1 0 1 2
$reads
my fitted = x.cluster_matrix ids fields
$reads
my values = fitted.values.realize
$reads"#;
    assert_eq!(
        roots(&format!("{USE}{code}")),
        ["0", "[[21.0, 20.0]]", "2", "14", "14"]
    );
}

#[test]
fn heatmaps_check_ids_and_tree_dimensions_before_reading_cells() {
    let setup = r#"use std::stats::cluster::*
my read i j = if i < 0: 0.0 else: builtin::abort "unexpected read"
my x = delayed 2 2 read
my ids = ["A","B"]
my wrong = diana [[0.0],[1.0],[2.0]]
"#;
    for (call, reason) in [
        (
            "x.cluster_matrix ids [\"a\"]",
            "wrong number of axis labels",
        ),
        ("x.cluster_matrix [\"A\",\"A\"] ids", "duplicate identifier"),
        ("x.cluster_matrix ids [\"a\",\"\"]", "empty identifier"),
        (
            "x.order_rows_by_tree wrong ids ids",
            "tree size does not match axis",
        ),
        (
            "x.order_cols_by_tree wrong ids ids",
            "tree size does not match axis",
        ),
    ] {
        let result = execute(
            &format!("{USE}{setup}my model = {call}\nmodel.row_ids"),
            &mut Vec::new(),
        );
        assert!(
            matches!(&result, Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}\n{result:?}"
        );
    }
}
