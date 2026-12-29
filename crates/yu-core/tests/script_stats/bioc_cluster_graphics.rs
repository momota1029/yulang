//! Cluster panels should also work when there is no separation to draw.
use super::{RunError, execute, roots};

const SETUP: &str = r#"use std::bioc::*
use std::bioc::pcatools::*
use std::bioc::graphs::*
use std::bioc::communities::*
use std::bioc::bluster::*
use std::mark::clusters::*
my labels = [9,9,-1]
my ids = ["p","q","r"]
my g = knn_graph [[],[],[]]
my points = [[0.0,0.0],[0.0,0.0],[0.0,0.0]]
my s = points.approx_silhouette labels
"#;

#[test]
fn constant_axes_isolates_and_tied_widths_yield_nonempty_panels() {
    let src = r#"my a = g.graph_plot points labels
my b = s.named_silhouette_plot ids
my p = points.radius_purity 0.0 labels
my c = s.named_separation_plot ids p
my d = labels.cluster_flow [0,0,0]
s.width
([a,b,c,d].map: \fig -> fig.width > 0.0 and fig.height > 0.0 and fig.contents.len > 0)
(b.height == c.height, b.contents.len < c.contents.len)
((knn_graph [[]]).graph_plot [[2.0,4.0]] [0]).contents.len > 0"#;
    assert_eq!(
        roots(&format!("{SETUP}{src}")),
        [
            "[0.0, 0.0, 0.0]",
            "[true, true, true, true]",
            "(true, true)",
            "true",
        ]
    );
}

#[test]
fn graph_axes_and_panel_labels_are_checked_before_rendering() {
    let fit = r#"my e = summarized ["row","col"] ids [[0,1,0],[1,3,2]]
my fit = e.assay_pca 0
"#;
    for (call, reason) in [
        ("g.graph_plot [[0.0,1.0]] labels", "number of graph points"),
        ("g.graph_plot [[1.0],[2.0],[3.0]] labels", "two coordinates"),
        ("g.graph_plot points [1]", "cluster labels"),
        ("fit.cluster_map 0 0 g labels", "distinct components"),
        ("fit.cluster_map_at [3] 0 1 g labels", "index out of bounds"),
        (
            "s.named_silhouette_plot [\"a\",\"a\",\"b\"]",
            "duplicate identifier",
        ),
        (
            "s.separation_plot (points.radius_purity 0.0 [9,-1,9])",
            "different cluster labels",
        ),
    ] {
        let result = execute(&format!("{SETUP}{fit}{call}"), &mut Vec::new());
        assert!(
            matches!(&result, Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}\n{result:?}"
        );
    }
}

const MATRIX: &str = r#"use std::stats::cluster::*
use std::bioc::ensemble::*
use std::mark::drawing::*
use std::mark::clusters::*
my zeros = [[0.0],[0.0],[0.0]]
my names = ["X","Y","Z"]
my tree = diana zeros
my z = zeros.cluster_matrix names ["a"]
"#;

#[test]
fn zero_height_trees_and_singletons_have_finite_axes() {
    let src = r#"my cut = tree.cut_dendrogram 3 names
my a = [[0.0]].cluster_matrix ["one"] ["column"]
my b = zeros.order_rows_by_tree tree names ["field"]
my c = [[0.0,0.0,0.0]].order_cols_by_tree tree ["field"] names
my panels = [tree.dendrogram,tree.named_dendrogram names,cut,z.clustered_heatmap,
    a.heatmap_values,b.clustered_heatmap_at 2.0,c.heatmap_values_at 3.0]
my has(fig:picture, text:str) = std::text::str::contains fig.contents text
panels.map: \fig -> fig.contents.len > 0 and not (has fig "NaN") and not (has fig "inf")
(has cut "end 2",has cut "start Height",has a.heatmap_values "start one")
(has z.heatmap_values "center 0",has z.heatmap_values "center −0")"#;
    assert_eq!(
        roots(&format!("{MATRIX}{src}")),
        [
            "[true, true, true, true, true, true, true]",
            "(true, true, true)",
            "(true, false)",
        ]
    );
}

#[test]
fn fixed_limits_saturate_the_color_but_not_the_measurement() {
    let src = r#"my values = [[-1.0e308,1.0e-320],[-0.004,1.23456],[0.0,1.0e308]]
my m = values.order_rows_by_tree tree names ["left","right"]
my tiny = m.heatmap_values_at 2.0e-320
my auto = m.heatmap_values
my has(fig:picture, text:str) = std::text::str::contains fig.contents text
(has tiny "center −1e308",has tiny "center 1e-320",has tiny "center 1.23",has tiny "center −0.004")
(has tiny "center −2e-320",has auto "center −2e-320",has auto "center −1e308")
(has tiny "255 255 255 center 1.23",has auto "30 54 77 center 1.23")"#;
    assert_eq!(
        roots(&format!("{MATRIX}{src}")),
        [
            "(true, true, true, true)",
            "(true, false, true)",
            "(true, true)",
        ]
    );
}

#[test]
fn reject_misaligned_trees_and_invalid_scales_before_drawing() {
    let bad = r#"my bad = clustered_matrix {row_ids:z.row_ids,col_ids:z.col_ids,
    row_order:[..[1,1,2]],col_order:z.col_order,row_tree:z.row_tree,
    col_tree:z.col_tree,values:z.values}
"#;
    for (call, reason) in [
        ("tree.cut_dendrogram 0 names", "invalid cluster count"),
        ("tree.cut_dendrogram 4 names", "invalid cluster count"),
        ("tree.named_dendrogram [\"a\"]", "number of axis labels"),
        (
            "tree.named_dendrogram [\"a\",\"b\",\"a\"]",
            "duplicate identifier",
        ),
        ("z.heatmap_values_at 0.0", "finite positive"),
        ("z.clustered_heatmap_at (-1.0)", "finite positive"),
        ("z.heatmap_values_at (1.0/0.0)", "finite positive"),
        ("bad.clustered_heatmap", "axis order does not match tree"),
    ] {
        let result = execute(&format!("{MATRIX}{bad}{call}"), &mut Vec::new());
        assert!(
            matches!(&result, Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}\n{result:?}"
        );
    }
}

#[test]
fn distance_deviations_and_gap_bars_work_with_two_rows_or_one_candidate() {
    let code = r#"use std::stats::gap::*
use std::stats::distance::*
use std::stats::ordination::*
my x = [[0.0,2.0],[1.0,1.0]]
my d = with_metric manhattan x
my fit = pcoa 1 d
my p = fit.pcoa_shepard ["A","B"] d
my curve = gap_summary [0.0] [[0.0],[0.0]]
my candidates = curve.gap_plot
my refs = x.gap_reference_plot 8 0 1
my pair = (fit.pcoa_discrepancies d)[0]
(pair.first,pair.second,pair.original)
[p,candidates,refs].map: \item -> item.contents.len > 0"#;
    assert_eq!(
        roots(&format!("{SETUP}{code}")),
        ["(0, 1, 2.0)", "[true, true, true]"]
    );
}

#[test]
fn reject_bad_axes_annotations_and_highlights_before_drawing() {
    let code = r#"use std::stats::gap::*
use std::stats::distance::*
use std::stats::ordination::*
my x = [[0.0,2.0],[1.0,1.0],[0.0,0.0]]
my d = with_metric euclidean x
my fit = pcoa 2 d
my curve = gap_summary [0.0] [[0.0],[0.0]]
"#;
    for (call, reason) in [
        ("fit.pcoa_plot 0 0 labels", "distinct PCoA axes"),
        ("fit.pcoa_plot 0 2 labels", "index out of bounds"),
        (
            r#"fit.pcoa_plot_at [(3,"x")] 0 1 labels"#,
            "index out of bounds",
        ),
        (
            r#"fit.pcoa_plot_at [(0,"")] 0 1 labels"#,
            "empty PCoA label",
        ),
        (
            r#"fit.pcoa_shepard ["p","p","r"] d"#,
            "duplicate identifier",
        ),
        ("curve.gap_plot_at 2", "invalid Gap group count"),
        ("x.gap_reference_plot 10 1 1", "distinct Gap columns"),
    ] {
        let result = execute(&format!("{SETUP}{code}{call}"), &mut Vec::new());
        assert!(
            matches!(&result, Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}\n{result:?}"
        );
    }
}

#[test]
fn validation_draws_without_reopening_the_source_or_requiring_nonzero_distances() {
    let code = r#"use std::stats::distance::*
use std::stats::ordination::*
my $reads = 0
my measured a b =
    &reads += 1
    euclidean a b
my space = with_metric measured [[0.0,0],[1.0,0],[0.0,1],[1.0,1],[1.0,1]]
my held = (landmark_pcoa [0,1,2] 2 space).validate_landmarks [3,4] space
($reads,held.stress)
my p = held.landmark_shepard ["A","B"]
my q = held.landmark_plot_at [(0,"A")] 0 1
my r = held.landmark_plot 0 1
[p,q,r].map: \g -> g.contents.len > 0
$reads"#;
    assert_eq!(
        roots(&format!("{SETUP}{code}")),
        ["(10, opt::nil)", "[true, true, true]", "10"]
    );
}
