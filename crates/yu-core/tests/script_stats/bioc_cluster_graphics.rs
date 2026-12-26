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
