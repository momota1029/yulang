//! Cluster-level and pointwise diagnostics on synthetic measurements.
use super::{RunError, close, execute, roots};

const USE: &str = r#"use std::bioc::*
use std::bioc::bluster::*
use std::bioc::communities::*
use std::bioc::delayed::*
use std::bioc::neighbors::*
use std::bioc::sparse::*
use std::stats::partitions::*
"#;

#[test]
fn rms_distance_includes_self_and_handles_singletons_and_zero_distances() {
    let src = r#"my x = [[0.0],[2.0],[6.0],[8.0],[19.0]]
my labels = [8,8,3,3,-1]
my m = sparsify x
my model = m.cluster_summary labels
(model.levels,model.sizes,model.centers)
(delayed_rows x).cluster_sums_of_squares labels
model.rmsd[2]
my s = x.kd_index.approx_silhouette labels
(s.other,s.width[4])
my flat = approx_silhouette [9,9,-3,1] [[0.0],[0.0],[0.0],[0.0]]
(flat.other,flat.width,flat.mean_width)"#;
    assert_eq!(
        roots(&format!("{USE}{src}")),
        [
            "([8, 3, -1], [2, 2, 1], [[1.0], [7.0], [19.0]])",
            "[2.0, 2.0, 0.0]",
            "opt::nil",
            "([3, 3, 8, 8, 3], 1.0)",
            "([-3, -3, 1, -3], [0.0, 0.0, 0.0, 0.0], 0.0)",
        ]
    );
}

#[test]
fn shifted_centers_and_scaled_norms_keep_small_deviations_and_large_coordinates() {
    let src = r#"my x = [[1.0e16],[1.0e16+2.0],[1.0e16+6.0],[1.0e16+8.0]]
my a = [9,9,-2,-2]
my s = x.approx_silhouette a
s.within[0]
s.nearest[0]
s.width[0]
my y = [[0.0],[2.0e200],[6.0e200],[8.0e200]]
my r = y.approx_silhouette a
r.width[0]
r.within[0]/1.0e200
case (y.cluster_rmsd a)[0]:
    just v -> v/1.0e200
    nil -> -1.0"#;
    let root2 = 2.0_f64.sqrt();
    close(
        &format!("{USE}{src}"),
        &[root2, 50.0_f64.sqrt(), 0.8, 0.8, root2, root2],
    );
}

#[test]
fn the_median_radius_includes_boundary_ties_and_the_query() {
    let src = r#"my x = [[0.0],[1.0],[2.0],[5.0],[6.0],[8.0]]
my a = [4,4,4,1,1,5]
my b = x.kd_index.neighbor_purity 2 a
my u = x.unweighted_purity 2 a
(b.radius,b.counts,b.maximum)
(u.maximum,b.purity[4],u.purity[5])
my z = [[0.0],[0.0],[0.0],[1.0],[2.0],[3.0]]
my codes = [7,7,-2,1,1,1]
my p = z.radius_purity 0.0 codes
(p.purity,p.maximum)
my w = z.radius_purity_with [1.0,2,1,1,1,1] 0.0 codes
(w.purity[0],w.purity[2],w.maximum[2])
(z.neighbor_purity_with [1.0,2,1,1,1,1] 1 codes).counts"#;
    assert_eq!(
        roots(&format!("{USE}{src}")),
        [
            "(2.0, [3, 3, 3, 2, 3, 2], [4, 4, 4, 1, 1, 5])",
            "([4, 4, 4, 1, 1, 1], 0.5, 0.5)",
            "([0.5, 0.5, 0.5, 1.0, 1.0, 1.0], [-2, -2, -2, 1, 1, 1])",
            "(0.75, 0.25, 7)",
            "[3, 3, 3, 1, 1, 1]",
        ]
    );
}

#[test]
fn pointwise_diagnostics_rejoin_by_id_and_summarize_by_original_label() {
    let src = r#"my x = [[0.0],[1.0],[9.0],[10.0]]
my labels = [0,1,0,1]
my s = x.approx_silhouette labels
my p = x.radius_purity 2.0 labels
my q = s.cluster_quality p
(q.levels,q.sizes,q.negative,q.purity,q.different)
my table = s.cluster_diagnostics ["a","b","c","d"] p
my e = summarized ["measure"] ["b","d","c","a"] [[1.0,10,9,0]]
my result = e.annotate_samples table
(result.sample_annotations[0],result.sample_groups_at(1).indices)
result.assay_at 0"#;
    assert_eq!(
        roots(&format!("{USE}{src}")),
        [
            "([0, 1], [2, 2], [1, 1], [0.5, 0.5], [0, 2])",
            r#"(["id", "cluster", "silhouette", "other", "purity", "maximum"], [[0, 1], [2, 3]])"#,
            "[[1.0, 10.0, 9.0, 0.0]]",
        ]
    );
}

#[test]
fn sparse_intersections_keep_both_orders_and_nesting_maps_alternative_to_reference() {
    let src = r#"my a = [11,11,11,-4,-4,18,18]
my b = [1,1,3,3,2,2,4]
my links = a.link_clusters b
(links.reference,links.alternative)
links.counts.realize
(links.weights.sparse_value 0 1,(a.link_clusters_by link_smaller b).weights.sparse_value 0 1)
my nested = a.nested_clusters b
(nested.closest,nested.fraction)
nested.proportions.realize
my pairs = a.unadjusted_pairwise_rand b
(pairs.correct,pairs.total)"#;
    assert_eq!(
        roots(&format!("{USE}{src}")),
        [
            "([11, -4, 18], [1, 3, 2, 4])",
            "[[2.0, 1.0, 0.0, 0.0], [0.0, 1.0, 1.0, 0.0], [0.0, 0.0, 1.0, 1.0]]",
            "(0.25, 0.5)",
            "([11, -4, -4, 18], [1.0, 0.5, 0.5, 1.0])",
            "[[1.0, 0.0, 0.0], [0.5, 0.5, 0.0], [0.0, 0.5, 0.5], [0.0, 0.0, 1.0]]",
            "([[1.0, 5.0, 6.0], [0.0, 0.0, 3.0], [0.0, 0.0, 0.0]], [[3.0, 6.0, 6.0], [0.0, 1.0, 4.0], [0.0, 0.0, 1.0]])",
        ]
    );
}

#[test]
fn the_rand_decomposition_and_modularity_diagonal_recover_the_whole_scores() {
    let src = r#"my a = [11,11,11,-4,-4,18,18]
my b = [1,1,3,3,2,2,4]
(a.pairwise_rand b).index
adjusted_rand_score a b
my comparisons = compare_clusterings [a,b,a]
comparisons[1][0]
comparisons[2][0]
(compare_clusterings_by rand_score [a,b])[0][1]
my g = sparsify [[0.0,2,0,0],[2.0,0,1,0],[0.0,1,0,3],[0.0,0,3,0]]
my p = g.pairwise_modularity [9,9,-3,-3]
p.observed[0][0]
p.expected[0][1]
p.values[0][0]+p.values[1][1]
p.values[0][1]"#;
    let ari = 2.0 / 23.0;
    close(
        &format!("{USE}{src}"),
        &[
            ari,
            ari,
            ari,
            1.0,
            5.0 / 7.0,
            2.0,
            35.0 / 12.0,
            23.0 / 72.0,
            -23.0 / 72.0,
        ],
    );
}

#[test]
fn sparse_group_reductions_never_allocate_by_the_ungrouped_row_extent() {
    let src = r#"my tall = sparse_matrix 1000000000 3 [999999999,999999999,4] [0,2,1] [1.0e308,1.0e308,6.0]
my z = tall.sparse_mean_samples [1,1,1]
(z.sizes,z.matrix.rows,z.matrix.row_index,z.matrix.values[0])
(z.matrix.values[1] > 6.66e307 and z.matrix.values[1] < 6.67e307)
my m = sparsify [[1.0,0,3,-1],[0.0,6,0,0],[2.0,8,1,-2]]
my total = m.sparse_sum_samples [0,0,3,0]
(total.levels,total.matrix.col_ptr,total.matrix.row_index,total.matrix.values)
(m.sparse_sum_features [7,-5,7]).matrix.realize
(m.sparse_mean_features [7,-5,7]).matrix.realize
my r = sparsify [[1.0e24,3.0,-1.0e24]]
(r.sparse_sum_samples [3,3,3]).matrix.values"#;
    assert_eq!(
        roots(&format!("{USE}{src}")),
        [
            "([3], 1000000000, [4, 999999999], 2.0)",
            "true",
            "([0, 3], [0, 2, 4], [1, 2, 0, 2], [6.0, 8.0, 3.0, 1.0])",
            "[[3.0, 8.0, 4.0, -3.0], [0.0, 6.0, 0.0, 0.0]]",
            "[[1.5, 4.0, 2.0, -1.5], [0.0, 6.0, 0.0, 0.0]]",
            "[3.0]",
        ]
    );
}

#[test]
fn invalid_weights_geometry_and_mismatched_partitions_abort() {
    for (expr, reason) in [
        ("x.approx_silhouette [7,7,7]", "at least two clusters"),
        ("x.cluster_rmsd [7,8]", "cluster labels"),
        ("(sparsify x).sparse_sum_samples [1,1]", "cluster labels"),
        ("x.radius_purity (-1.0) a", "purity radius"),
        ("x.neighbor_purity 3 a", "neighbor rank"),
        (
            "x.radius_purity_with [1.0,0,0] 0.0 a",
            "zero neighborhood weight",
        ),
        (
            "x.neighbor_purity_with [1.0,-1,1] 1 a",
            "negative neighborhood weight",
        ),
        (
            "x.neighbor_purity_with [1.0,1] 1 a",
            "unequal column lengths",
        ),
        (
            "(x.approx_silhouette a).cluster_quality (x.radius_purity 1.0 [1,1,2])",
            "different cluster labels",
        ),
        ("compare_clusterings [[0,1,1],[0]]", "cluster labels"),
        (
            "(link_clusters_by (\\x i j -> 0.0) a a).weights",
            "invalid cluster link",
        ),
        (
            "(delayed 2 2 (\\i j -> 0.0/0.0)).cluster_summary [1,2]",
            "nonfinite matrix entry",
        ),
    ] {
        let src = format!("{USE}my x = [[0.0],[1.0],[2.0]]\nmy a = [1,2,2]\n{expr}");
        let result = execute(&src, &mut Vec::new());
        assert!(
            matches!(&result, Err(RunError::Abort(s)) if s.contains(reason)),
            "{expr}: {result:?}"
        );
    }
}
