"""Values used to draw statistical figures, independent of a renderer."""

import numpy as np
from scipy import stats


def distribution_graphics(suite):
    rng = np.random.default_rng(8)
    x = np.r_[np.round(rng.lognormal(size=80), 1), -0.2]
    edges = np.array([0, 0.5, 1, 1.2, 2, 5, 9])
    counts = np.histogram(x, edges)[0]
    cumulative = stats.ecdf(x).cdf
    q1, median, q3 = np.quantile(x, [0.25, 0.5, 0.75])
    margin = 1.5 * (q3 - q1)
    interior = (x >= q1 - margin) & (x <= q3 + margin)
    h = 0.9 * min(x.std(ddof=1), (q3 - q1) / 1.34) * x.size**-0.2
    grid = np.linspace(x.min() - 3 * h, x.max() + 3 * h, 51)
    density = stats.gaussian_kde(x, bw_method=h / x.std(ddof=1))(grid)
    suite.run(
        ["::plot_data"],
        f"""
my x = {x.tolist()}
my h = histogram_data {edges.tolist()} x
my c = ecdf_points x
my b = box_summary 1.5 x
my density = density_grid 51 (bandwidth_nrd0 x) x
""",
        [
            ("h.counts", counts),
            ("h.excluded", x.size - counts.sum()),
            ("h.mass", counts / counts.sum()),
            ("h.density", np.histogram(x, edges, density=True)[0]),
            ("h.midpoints", (edges[1:] + edges[:-1]) / 2),
            ("c.x", cumulative.quantiles),
            ("c.before", np.r_[0, cumulative.probabilities[:-1]]),
            ("c.after", cumulative.probabilities),
            ("b.lower", x[interior].min()),
            ("b.upper", x[interior].max()),
            ("b.outliers", x[~interior]),
            ("[b.q1,b.median,b.q3]", [q1, median, q3]),
            ("b.lower_fence", q1 - margin),
            ("b.upper_fence", q3 + margin),
            ("sturges_bins x", np.histogram_bin_edges(x, "sturges").size - 1),
            ("fd_width x", 2 * stats.iqr(x) / np.cbrt(x.size)),
            ("histogram_breaks x", np.histogram_bin_edges(x, "auto")),
            ("equal_breaks 7 x", np.histogram_bin_edges(x, 7)),
            ("density.bandwidth", h),
            ("density.x", grid),
            ("density.density", density),
        ],
    )
    n = 30
    j = np.arange(1, n + 1)
    limits = stats.beta.ppf(np.array([[0.025], [0.975]]), j, n + 1 - j)
    for law, ref in [("normal 0 1", stats.norm), ("student_t 5", stats.t(5))]:
        slope = (q3 - q1) / (ref.ppf(0.75) - ref.ppf(0.25))
        suite.run(
            ["::plot_data", "::laws"],
            f"""
my law = {law}
my limits = qq_band 0.95 law {n}
my line = qq_line law {x.tolist()}
""",
            [
                ("limits.lower", ref.ppf(limits[0])),
                ("limits.upper", ref.ppf(limits[1])),
                ("line.slope", slope),
                ("line.intercept", q1 - slope * ref.ppf(0.25)),
            ],
        )


def r_bandwidth(suite):
    data = [[2, 2, 2], [0, 0, 0], [1, 1, 1, 1, 1, 8], [1, 2, 3, 5, 6, 9]]
    refs = suite.r_values([f"bw.nrd0(c({str(values)[1:-1]}))" for values in data])
    suite.run(
        ["::plot_data"],
        "",
        [(f"bandwidth_nrd0 {x}", ref) for x, ref in zip(data, refs, strict=True)],
    )
