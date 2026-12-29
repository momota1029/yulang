//! Local geometry and precomputed neighbor sets.
use super::{RunError, close, execute, roots};

const DATA: &str = r#"use std::bioc::manifold::*
use std::bioc::neighbors::*
use std::stats::distance::*
my a = [[0.0],[1.0],[2.0],[4.0],[9.0],[10.0],[11.0]]
my b = [[0.0],[1.0],[10.0],[4.0],[2.0],[9.0],[11.0]]
"#;

#[test]
fn ranks_exclude_self_and_a_sweep_preserves_the_requested_order() {
    let body = r#"my fits = a.embedding_sweep [2,1,3,2] b
fits[0].shared
fits[0].intrusions
fits[0].omissions
fits[1].shared
fits[2].omissions
fits[3].intrusions
(a.embedding_quality_at 2 [4,3,4] b).omissions
my ties = [[0.0],[0.0],[0.0],[0.0],[0.0]]
(ties.embedding_quality 2 ties).shared
((a.find_knn 2).neighbor_overlap (b.find_knn 2)).shared"#;
    assert_eq!(
        roots(&format!("{DATA}{body}")),
        [
            "[1, 1, 0, 1, 0, 1, 1]",
            "[2, 2, 7, 2, 7, 2, 2]",
            "[3, 3, 7, 3, 6, 2, 2]",
            "[1, 1, 0, 0, 0, 0, 0]",
            "[2, 2, 5, 2, 4, 1, 1]",
            "[2, 2, 7, 2, 7, 2, 2]",
            "[6, 3, 6]",
            "[2, 2, 2, 2, 2]",
            "[1, 1, 0, 1, 0, 1, 1]",
        ]
    );
}

#[test]
fn reversing_the_maps_exchanges_the_two_penalties() {
    let body = r#"my result = embedding_quality 2 b a
result.trustworthiness
result.continuity
result.local_trustworthiness[2]
result.local_continuity[0]
result.retention
result.lcmc
b.trustworthiness 2 a
continuity 2 a b
a.trustworthiness 3 a"#;
    close(
        &format!("{DATA}{body}"),
        &[
            25. / 49.,
            23. / 49.,
            0.,
            4. / 7.,
            5. / 14.,
            1. / 42.,
            23. / 49.,
            25. / 49.,
            1.,
        ],
    );
}

#[test]
fn subset_reads_only_requested_pairs_but_ranks_against_every_row() {
    let body = r#"my value i j =
    if i == 0 and j > 0: 1.0*j
    else: builtin::abort "unexpected pair"
my d = indexed_distances 7 value
my comparison = with_metric manhattan b
my fits = d.embedding_sweep_distances_at [2,1] [0] comparison
fits[0].intrusions
fits[0].omissions
fits[1].shared
fits[1].subjects
(d.find_knn_distances 0).index
(d.embedding_quality_distances_at 3 [0] d).local_continuity"#;
    assert_eq!(
        roots(&format!("{DATA}{body}")),
        [
            "[2]",
            "[3]",
            "[1]",
            "7",
            "[[], [], [], [], [], [], []]",
            "[1.0]"
        ]
    );
}

#[test]
fn shifts_keep_both_ranks_for_ties_and_ask_only_for_the_focal_row() {
    let body = r#"my value i j =
    if i == 0 and j > 0: 1.0*j
    else: builtin::abort "unexpected pair"
my d = indexed_distances 7 value
my delta = d.neighborhood_changes_distances 2 0 (with_metric manhattan b)
delta.kept.map: \p -> p.id
delta.lost.map: \p -> (p.id,p.original_rank,p.display_rank)
delta.gained.map: \p -> (p.id,p.original_rank,p.display_rank)
[delta.gained[0].original_distance,delta.gained[0].display_distance]
my ties = [[0.0],[0.0],[0.0],[0.0],[0.0]]
my moved = ties.neighborhood_changes 3 1 [[2.0],[0.0],[4.0],[3.0],[1.0]]
moved.kept.map: \p -> (p.id,p.display_rank)
moved.lost.map: \p -> p.id
moved.gained.map: \p -> p.id
builtin::length (a.neighborhood_changes 6 0 b).lost"#;
    assert_eq!(
        roots(&format!("{DATA}{body}")),
        [
            "[1]",
            "[(2, 2, 5)]",
            "[(4, 4, 2)]",
            "[4.0, 2.0]",
            "[(0, 2), (3, 3)]",
            "[2]",
            "[4]",
            "0"
        ]
    );
}

#[test]
fn tied_boundaries_fill_independently_on_the_two_sides() {
    let body = r#"my x = [[0.0],[1.0],[1.0],[1.0],[1.0],[2.0]]
my y = [[0.0],[1.0],[2.0],[2.0],[5.0],[2.0]]
my pair = x.neighborhood_bounds 2 0.0 0 y
pair.original.closer
pair.original.tied
pair.display.closer
pair.display.tied
[pair.original.slots,pair.display.slots]
[pair.min_shared,pair.shared,pair.max_shared]
my swapped = y.neighborhood_bounds 2 0.0 0 x
swapped.expected_shared == pair.expected_shared
my near = [[0.0],[0.25],[0.5],[1.0],[2.0],[3.0]]
my wide = near.neighborhood_bounds 3 0.5 0 y
wide.original.closer
wide.original.tied
wide.original.slots"#;
    assert_eq!(
        roots(&format!("{DATA}{body}")),
        [
            "[]",
            "[1, 2, 3, 4]",
            "[1]",
            "[2, 3, 5]",
            "[2, 1]",
            "[0, 2, 2]",
            "true",
            "[1]",
            "[2, 3, 4]",
            "2"
        ]
    );
}

#[test]
fn duplicate_cuts_read_each_nonself_distance_once_per_geometry() {
    let body = r#"my $count = 0
my get i j =
    &count += 1
    if i == 0 and j > 0: 0.0 else: builtin::abort "unexpected pair"
my d = indexed_distances 7 get
my fits = d.retention_bounds_distances_at [2,5,5,6,3,1] 0.0 [0] d
$count
fits.map: \s -> s.min_shared[0]
fits.map: \s -> s.max_shared[0]
fits[1].upper
fits[4].expected_retention
fits[4].retention"#;
    assert_eq!(
        roots(&format!("{DATA}{body}")),
        [
            "12",
            "[0, 4, 4, 6, 0, 0]",
            "[2, 5, 5, 6, 3, 1]",
            "1.0",
            "0.5",
            "1.0"
        ]
    );
}

#[test]
fn overlap_handles_two_empty_sets_and_asymmetric_query_sizes() {
    let body = r#"my left = neighbor_result {index:[[3,1],[],[],[1]],distance:[[1,1],[],[],[2]],nsubjects:4}
my right = neighbor_result {index:[[3,1,0],[],[2],[]],distance:[[1,1,2],[],[1],[]],nsubjects:4}
my x = left.neighbor_overlap right
x.mean_recall
x.mean_precision
x.mean_jaccard
x.precision[0]
x.jaccard[1]"#;
    close(
        &format!("{DATA}{body}"),
        &[0.75, 2. / 3., 5. / 12., 2. / 3., 1.],
    );
}

#[test]
fn invalid_diagnostics_fail_before_comparison() {
    for (call, reason) in [
        ("a.embedding_quality 0 b", "0 < k"),
        ("a.embedding_sweep [1,4] b", "n/2"),
        ("a.embedding_quality 1 [[1.0]]", "unmatched embedding"),
        ("a.embedding_sweep_at [2] [] b", "empty embedding"),
        ("a.embedding_sweep_at [2] [7] b", "out of bounds"),
        ("a.embedding_sweep [] b", "empty embedding"),
        ("a.neighborhood_changes 2 (-1) b", "out of bounds"),
        ("a.neighborhood_changes 7 0 b", "0 < k < n"),
        ("a.neighborhood_changes 2 0 [[1.0]]", "unmatched embedding"),
        ("a.neighborhood_bounds 0 0.0 0 b", "0 < k < n"),
        ("a.neighborhood_bounds 2 (-0.01) 0 b", "relative tolerance"),
        ("a.retention_bounds [2] 1.01 b", "relative tolerance"),
        ("a.retention_bounds [1,7] 0.0 b", "0 < k < n"),
        ("a.retention_bounds_at [2] 0.1 [] b", "empty embedding"),
        ("a.retention_bounds_at [2] 0.1 [7] b", "out of bounds"),
        ("x.neighbor_overlap x", "repeated neighbor"),
        ("y.neighbor_overlap y", "unmatched neighbor distances"),
        ("z.neighbor_overlap z", "nonnegative distance"),
    ] {
        let setup = r#"my x = neighbor_result {index:[[1,1]],distance:[[1,2]],nsubjects:2}
my y = neighbor_result {index:[[1]],distance:[[]],nsubjects:2}
my z = neighbor_result {index:[[1]],distance:[[-1.0]],nsubjects:2}
"#;
        let result = execute(&format!("{DATA}{setup}{call}"), &mut Vec::new());
        assert!(
            matches!(&result, Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}\n{result:?}"
        );
    }
}
