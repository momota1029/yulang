use super::{RunError, close, execute, roots};

#[test]
fn a_distance_source_drives_hierarchy_density_and_silhouettes() {
    let source = r#"use std::stats::distance::*
use std::stats::methods::*
struct stations {km:list float} with:
    impl Dissimilarity:
        pub s.point_count = builtin::length s.km
        pub s.distance_of pair = s.km[pair[1]]-s.km[pair[0]]
my stops = stations {km:[0,1,6,8]}
my t = stops.linkage "complete"
stops.distance 3 0
stops.distance 2 2
stops.condensed_distances
t.heights
t.cophenetic_distances
t.cut 2
t.cut_height 2
(stops.density_clusters 2 2).labels
(stops.silhouettes (t.cut 2)).nobs
my tab = ["a","b","a"].counts
tab.counts"#;
    assert_eq!(
        roots(source),
        [
            "8.0",
            "0.0",
            "[1.0, 6.0, 8.0, 5.0, 7.0, 2.0]",
            "[1.0, 2.0, 8.0]",
            "[1.0, 8.0, 8.0, 8.0, 8.0, 2.0]",
            "[0, 0, 1, 1]",
            "[0, 0, 1, 1]",
            "[0, 0, 1, 1]",
            "4",
            "[2, 1]"
        ]
    );
}

#[test]
fn tied_heights_keep_children_before_parents_and_preserve_the_row_order() {
    let source = r#"use std::stats::cluster::*
my t = hclust "ward" [[0],[8],[0],[8],[8]]
t.cut 5
t.cut_height 0
t.cut 2
t.cut 1
t.merged_sizes
my all = hclust "average" [[0],[0],[0],[0]]
all.cut_height 0
all.cophenetic_distances"#;
    assert_eq!(
        roots(source),
        [
            "[0, 1, 2, 3, 4]",
            "[0, 1, 0, 1, 1]",
            "[0, 1, 0, 1, 1]",
            "[0, 0, 0, 0, 0]",
            "[2, 2, 3, 5]",
            "[0, 0, 0, 0]",
            "[0.0, 0.0, 0.0, 0.0, 0.0, 0.0]"
        ]
    );
}

#[test]
fn dbscan_attaches_a_shared_border_point_once_and_keeps_isolated_noise() {
    let source = r#"use std::stats::cluster::*
my rows = [[-1.2],[-1.15],[-1.1],[-0.7],[0],[0.7],[1.1],[1.15],[1.2],[4]]
my fit = dbscan 0.75 4 rows
fit.labels
fit.core
fit.noise
fit.clusters"#;
    assert_eq!(
        roots(source),
        [
            "[0, 0, 0, 0, 0, 1, 1, 1, 1, -1]",
            "[true, true, true, true, false, true, true, true, true, false]",
            "1",
            "2"
        ]
    );
}

#[test]
fn distances_and_agreement_do_not_depend_on_arbitrary_cluster_names() {
    close(
        r#"use std::stats::partitions::*
my x = [[0],[1],[6],[8]]
my labels = [-17,-17,10000,10000]
my s = silhouette_samples x labels
s[0]
s[1]
s[2]
s[3]
calinski_harabasz x labels
davies_bouldin x labels
adjusted_rand_score labels [5,5,2,2]
adjusted_rand_score labels [0,1,1,0]
normalized_mutual_info labels [1,1,2,2]
rand_score [3] [2]
silhouette_score [[0],[0],[0]] [1,2,2]"#,
        &[
            6.0 / 7.0,
            5.0 / 6.0,
            7.0 / 11.0,
            11.0 / 15.0,
            33.8,
            3.0 / 13.0,
            1.0,
            -0.5,
            1.0,
            1.0,
            0.0,
        ],
    );
}

#[test]
fn invalid_distance_tables_trees_and_labels_stop_before_scoring() {
    for (call, reason) in [
        ("distance (precomputed [[0,2],[1,0]]) 0 1", "symmetric"),
        ("distance (precomputed [[1]]) 0 0", "zero diagonal"),
        ("distance (precomputed [[0]]) 0 1", "point index"),
        ("pairwise_distances [[1,2],[1]]", "ragged"),
        ("(hclust \"other\" [[0],[1]]).heights", "unknown linkage"),
        ("(hclust \"ward\" [[0]]).heights", "at least two"),
        ("(hclust \"single\" [[0],[1]]).cut 3", "cluster count"),
        ("silhouette_samples [[1],[2],[3]] [0,0,0]", "2 to n-1"),
        ("silhouette_samples [[1],[2],[3]] [0,1,2]", "2 to n-1"),
        ("dbscan 2 0 [[1],[2]]", "minimum neighborhood"),
    ] {
        let source = format!(
            "use std::stats::distance::*\nuse std::stats::cluster::*\nuse std::stats::partitions::*\n{call}"
        );
        let r = execute(&source, &mut Vec::new());
        assert!(
            matches!(&r,Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}: {r:?}"
        );
    }
}

#[test]
fn linkage_functions_preserve_the_meaning_of_each_merge_height() {
    close(
        r#"use std::stats::methods::*
my rows = [[0],[1],[5]]
my d = rows.pairwise_distances.precomputed
rows.hclust_single.heights[1]
d.linkage_complete.heights[1]
rows.hclust_average.heights[1]
d.linkage_weighted.heights[1]
rows.hclust_ward.heights[1]"#,
        &[4., 5., 4.5, 4.5, 27.0_f64.sqrt()],
    );
}

#[test]
fn tied_division_heights_use_the_same_rightmost_merge_for_full_and_partial_trees() {
    // The first splinter takes row 3, leaving both endpoints of the diameter
    // in the other group. Two adjacent gaps have height 10 even though the
    // pairwise distances are distinct. R's cluster::diana joins the right one first.
    let source = r#"use std::stats::cluster::*
use std::stats::distance::*
use std::stats::methods::*
my s = precomputed [[0.0,10,1,8],[10.0,0,2,7],[1.0,2,0,9],[8.0,7,9,0]]
my t = s.diana_distances
(t.left,t.right,t.heights,t.merged_sizes)
(t.leaf_order,t.leaf_depths,t.leaf_heights)
(t.cut 2,s.diana_distance_groups 2,t.cut 3)
(t.cut_height 9.0,t.cut_height 10.0)"#;
    assert_eq!(
        roots(source),
        [
            "([0, 1, 4], [2, 3, 5], [1.0, 10.0, 10.0], [2, 2, 4])",
            "([0, 2, 1, 3], [2, 2, 2, 2], [1.0, 10.0, 1.0, 10.0])",
            "([0, 1, 0, 1], [0, 1, 0, 1], [0, 1, 0, 2])",
            "([0, 1, 0, 2], [0, 0, 0, 0])",
        ]
    );
}

#[test]
fn divisive_splits_scale_nonzero_costs_and_expose_undefined_coefficients() {
    let code = r#"use std::stats::cluster::*
my partition size =
    my x = [[0.0],[0.0],[size],[size]]
    my t = diana x
    (t.cut 2,diana_groups 2 x,t.hierarchy_coefficient)
partition 1.0e-320
partition 1.0e308
my same = diana [[1.0],[1.0],[1.0],[1.0]]
(same.cut 2,same.cut 3,same.leaf_depths,same.hierarchy_coefficient)
my two = hclust_complete [[0.0],[2.0]]
(two.leaf_order,two.leaf_heights,two.hierarchy_coefficient)"#;
    assert_eq!(
        roots(code),
        [
            "([0, 0, 1, 1], [0, 0, 1, 1], opt::just 1.0)",
            "([0, 0, 1, 1], [0, 0, 1, 1], opt::just 1.0)",
            "([0, 1, 1, 1], [0, 1, 2, 2], [1, 2, 3, 3], opt::nil)",
            "([0, 1], [2.0, 2.0], opt::just 0.0)",
        ]
    );
}

#[test]
fn diana_caches_each_unordered_pair_and_skips_trivial_cuts() {
    let code = r#"use std::stats::cluster::*
use std::stats::distance::*
my $calls = 0
my measured x y =
    if not (x[0] < y[0]): builtin::abort "distance order"
    &calls += 1
    y[0]-x[0]
my x = with_metric measured [[0.0],[1.0],[2.0],[7.0],[8.0],[9.0]]
my single = diana_distance_groups 1 x
my leaves = diana_distance_groups 6 x
($calls,single,leaves)
my t = diana_distances x
($calls,t.cut 2)
my early = diana_distance_groups 3 x
($calls,early,t.cut 3)"#;
    assert_eq!(
        roots(code),
        [
            "(0, [0, 0, 0, 0, 0, 0], [0, 1, 2, 3, 4, 5])",
            "(15, [0, 0, 0, 1, 1, 1])",
            "(30, [0, 1, 1, 2, 2, 2], [0, 1, 1, 2, 2, 2])",
        ]
    );
}

#[test]
fn tree_layout_rejects_reused_children_forward_edges_and_bad_heights() {
    let setup = r#"use std::stats::cluster::*
my make left right heights counts =
    cluster_tree {size:3,left:left,right:right,heights:heights,merged_sizes:counts}
"#;
    for (call, reason) in [
        ("diana [[0.0]]", "at least two points"),
        ("diana_groups 0 [[0.0],[1.0]]", "invalid cluster count"),
        ("diana_groups 3 [[0.0],[1.0]]", "invalid cluster count"),
        ("leaf_order (make [0] [1] [1.0] [2])", "tree dimensions"),
        (
            "leaf_depths (make [0,0] [1,3] [1.0,2] [2,3])",
            "invalid cluster child",
        ),
        (
            "leaf_heights (make [0,1] [3,2] [1.0,2] [2,3])",
            "invalid cluster child",
        ),
        (
            "leaf_order (make [0,2] [1,3] [2.0,1] [2,3])",
            "decreasing cluster heights",
        ),
        (
            "hierarchy_coefficient (make [0,2] [1,3] [1.0,2] [2,2])",
            "invalid cluster size",
        ),
    ] {
        let result = execute(&format!("{setup}{call}"), &mut Vec::new());
        assert!(
            matches!(&result, Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}\n{result:?}"
        );
    }
}

#[test]
fn indexed_distances_accept_inferred_and_counting_callbacks_without_an_index_table() {
    let code = r#"use std::stats::distance::*
use std::stats::methods::*
my f i j = if i < j: 1.0 else: 2.0
my source = indexed_distances 2 f
(source.distance 1 0,source.distance 0 1)
my $reads = 0
my measured i j =
    &reads += 1
    if not (i < j): builtin::abort "unexpected query"
    1.0*(j-i)
my n = 1000000000
my space = n.indexed_distances measured
(space.point_count,space.distance 4 4)
$reads
my model = space.landmark_pcoa [100,500000000,0] 1
$reads
my xy = model.project_landmarks [1,999999999,100] space
$reads
my width = euclidean xy[0] xy[1]
(width > 999999997.999 and width < 999999998.001)
my km = [1.0,4.0,8.0]
my route i j = km[j]-km[i]
(indexed_distances 3 route).condensed_distances"#;
    assert_eq!(
        roots(code),
        [
            "(1.0, 1.0)",
            "(1000000000, 0.0)",
            "0",
            "3",
            "9",
            "true",
            "[3.0, 7.0, 4.0]"
        ]
    );
}

#[test]
fn indexed_distances_check_size_indices_and_only_requested_values() {
    let setup = r#"use std::stats::distance::*
my bad i j = if i == 0: -1.0 else: 1.0/0.0
"#;
    for (call, reason) in [
        (
            "distance (indexed_distances 0 bad) 0 0",
            "empty distance space",
        ),
        (
            "distance (indexed_distances 3 bad) 3 0",
            "invalid point index",
        ),
        (
            "distance (indexed_distances 3 bad) 2 0",
            "nonnegative distance",
        ),
        (
            "distance (indexed_distances 3 bad) 1 2",
            "nonnegative distance",
        ),
    ] {
        let result = execute(&format!("{setup}{call}"), &mut Vec::new());
        assert!(
            matches!(&result, Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}\n{result:?}"
        );
    }
}
