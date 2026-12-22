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
