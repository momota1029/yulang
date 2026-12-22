use super::{RunError, execute, roots};

#[test]
fn ordinary_statistics_build_self_contained_yumark_pictures() {
    assert_eq!(
        roots(
            r#"use std::mark::stats::*
use std::stats::methods::*
my x = [0.2,0.3,0.7,0.9]
my y = [2,1,5,6]
my fit = [[1],[2],[3],[4]].bayes_lm 1 2 1 y
my chart = fit.residual_plot
chart.width
chart.height
(x.histogram_plot [0,0.4,1]).contents == (histogram_plot [0,0.4,1] x).contents
(y.forecast_plot (fit.predict_interval 0.9 [[5]])).contents.len > 0
((fit.credible 0.9).coefficient_plot ["a","b"]).contents.len > 0
(x.ecdf_plot).contents.contains "0.2"
[9.0].time_plot.contents.len > 0"#
        ),
        ["38000.0", "12500.0", "true", "true", "true", "true", "true"]
    );
}

#[test]
fn statistical_figures_reject_misaligned_inputs_and_implicit_clipping() {
    for (call, reason) in [
        ("histogram_plot [0,1] [0,1,2]", "cover the sample"),
        ("scatter_plot [1,2] [1]", "unequal column"),
        (r#"box_plot ["A"] [[1],[2]]"#, "unequal column"),
        (r#"interval_plot 0 ["A"] [0] [1] [-1]"#, "reversed interval"),
        ("trace_plot [[1],[2]]", "multiple draws"),
        ("roc_plot [0,0,0] [1,2,3]", "both classes"),
        (
            r#"bar_plot ["label\twith tab"] [1]"#,
            "tab in drawing label",
        ),
    ] {
        let src = format!("use std::mark::stats::*\n({call}).width");
        let r = execute(&src, &mut Vec::new());
        assert!(
            matches!(&r, Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}: {r:?}"
        );
    }
}
