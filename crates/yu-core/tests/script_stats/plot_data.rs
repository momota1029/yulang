use super::{RunError, close, execute, roots};

#[test]
fn histograms_keep_the_last_endpoint_and_account_for_excluded_values() {
    assert_eq!(
        roots(
            r#"use std::stats::methods::*
my x = [-2,0,0,1,2,4,5]
my h = x.histogram_data [0,1,2,4]
h.counts
h.included
h.excluded
x.ecdf_points.x
[3,3,3].histogram_breaks
([1,2,2,3,4,5,5,6,7,15].box_summary 1.5).outliers"#
        ),
        [
            "[2, 1, 2]",
            "5",
            "2",
            "[-2.0, 0.0, 1.0, 2.0, 4.0, 5.0]",
            "[2.5, 3.5]",
            "[15.0]"
        ]
    );
}

#[test]
fn ecdf_ties_and_known_order_statistic_limits() {
    close(
        r#"use std::stats::plot_data::*
use std::stats::laws::*
my ec = ecdf_points [1,2,2,2,4]
ec.before[1]
ec.after[1]
ec.after[2]
my limits = qq_band 0.9 (uniform 0 1) 1
limits.lower[0]
limits.upper[0]
my xs = [1,2,3,4,5]
my line = qq_line (uniform 0 1) xs
line.slope
line.intercept
(bandwidth_nrd0 [0,0,0])/(bandwidth_nrd0 [4,4,4])
(grid_points 3 (-1.0e300) 1.0e300)[1]"#,
        &[0.2, 0.8, 1., 0.05, 0.95, 4., 1., 0.25, 0.],
    );
}

#[test]
fn grids_and_distribution_summaries_reject_undefined_inputs() {
    for (call, reason) in [
        ("grid_points 1 0 1", "two grid points"),
        ("histogram_data [2,4] [0,1]", "no observations"),
        ("histogram_breaks []", "empty sample"),
        ("box_summary (-1) [1,2]", "multiplier"),
        ("bandwidth_nrd0 [1]", "two observations"),
        ("equal_breaks 0 [1,2]", "positive bin"),
    ] {
        let src = format!("use std::stats::plot_data::*\n{call}");
        let r = execute(&src, &mut Vec::new());
        assert!(
            matches!(&r, Err(RunError::Abort(msg)) if msg.contains(reason)),
            "{call}: {r:?}"
        );
    }
}
