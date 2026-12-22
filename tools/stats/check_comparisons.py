"""Independent-group contrasts, studentized range and simultaneous intervals."""

import numpy as np
from scipy import integrate, optimize, stats


def angular_tail(x, df):
    # After projecting three standard normals off the constant vector the
    # direction in the plane is uniform. The nearest of the six signed
    # pairwise contrasts makes an angle in [0,pi/6]. The squared radius
    # is chi-square(2), independent of the direction and the denominator.
    def integrand(angle):
        ratio = (x / np.cos(angle)) ** 2 / (2 * df)
        return np.exp(-0.5 * df * np.log1p(ratio))

    return (6 / np.pi) * integrate.quad(integrand, 0, np.pi / 6, epsabs=1e-18, epsrel=2e-14)[0]


def range_distribution(suite):
    for k, df in [(2, 7), (3, 2.4), (4, 15), (8, 55), (20, 230), (31, np.inf), (100, 10)]:
        law = stats.studentized_range(k, df)
        points = np.array([0.1, 1, 2.5, 3, 3.2, 4, 6, 9, 12])
        levels = [0.001, 0.1, 0.5, 0.95, 0.99]
        nu = df if np.isfinite(df) else "(1.0/0.0)"
        suite.run(
            ["::comparisons"],
            f"""
my law = studentized_range {k} {nu}
my xs = {points.tolist()}
my ps = {levels}
""",
            [
                ("xs.map (\\x -> law.cdf x)", law.cdf(points)),
                ("xs.map (\\x -> law.sf x)", law.sf(points)),
                ("xs.map (\\x -> law.pdf x)", law.pdf(points)),
                ("ps.map (\\p -> law.ppf p)", law.ppf(levels)),
            ],
            rtol=4e-9,
            atol=3e-11,
        )
    # Integrating the entire scale mixture numerically can miss much of
    # the far tail at one degree of freedom. Use the absolute-t identity
    # and the angular integral above as independent references.
    p = 0.9999
    q2 = np.sqrt(2) * stats.t.isf((1 - p) / 2, 1)
    q3 = optimize.brentq(lambda q: angular_tail(q, 1) - (1 - p), 0, 1e6)
    suite.run(
        ["::comparisons"],
        """
my a = studentized_range 2 1
my b = studentized_range 3 1
my c = studentized_range 3 57
""",
        [
            ("a.ppf 0.9999", q2),
            ("b.ppf 0.9999", q3),
            ("a.sf 10000", 2 * stats.t.sf(10000 / np.sqrt(2), 1)),
            ("b.sf 10000", angular_tail(10000, 1)),
            ("c.sf 12", angular_tail(12, 57)),
            # Leading term at the origin is independent of df for k=3.
            ("b.cdf 1.0e-9", np.sqrt(3) * 1e-18 / (2 * np.pi)),
            ("a.cdf 1.0e-9", np.sqrt(2) * 1e-9 / np.pi),
            ("b.ppf 1.0e-12", np.sqrt(2 * np.pi / np.sqrt(3)) * 1e-6),
        ],
        rtol=5e-9,
        atol=0,
    )


def simultaneous_means(suite):
    for groups in [
        [[1, 2, 5, 3], [6, 7, 8]],
        [[3, 5, 5, 8], [7, 7, 12, 15], [15, 18, 19, 21]],
        [[1, 2, 5], [9, 2, 1, 1, 5], [3, 11, 8, 2], [4, 8, 3, 6, 2, 1]],
    ]:
        k = len(groups)
        i, j = np.triu_indices(k, 1)
        ns = np.array([len(g) for g in groups])
        means = np.array([np.mean(g) for g in groups])
        variance = np.array([np.var(g, ddof=1) for g in groups])
        df = ns.sum() - k
        mse = np.dot(ns - 1, variance) / df
        for equal, method in [(True, "tukey_hsd"), (False, "games_howell")]:
            ref = stats.tukey_hsd(*groups, equal_var=equal)
            interval = ref.confidence_interval(0.90)
            v = (mse if equal else variance) / ns
            se = np.sqrt(v[i] + v[j])
            q = np.abs(means[i] - means[j]) * np.sqrt(2) / se
            pair_df = se**4 / (v[i] ** 2 / (ns[i] - 1) + v[j] ** 2 / (ns[j] - 1))
            suite.run(
                ["::methods"],
                f"my groups = {groups}\nmy m = groups.{method} 0.90",
                [
                    ("m.first", i),
                    ("m.second", j),
                    ("m.estimate", ref.statistic[i, j]),
                    ("m.stderr", se),
                    ("m.df", np.full(len(i), df) if equal else pair_df),
                    ("m.statistic", q),
                    ("m.p_value", ref.pvalue[i, j]),
                    ("m.lower", interval.low[i, j]),
                    ("m.upper", interval.high[i, j]),
                ],
                rtol=1e-9,
                atol=1e-10,
            )
        weights = np.r_[1 - k, np.ones(k - 1)]
        estimate = np.dot(weights, means)
        se = np.sqrt(mse * np.sum(weights**2 / ns))
        t = estimate / se
        f = t**2 / (k - 1)
        t_width = stats.t.ppf(0.975, df) * se
        f_width = np.sqrt((k - 1) * stats.f.ppf(0.95, k - 1, df)) * se
        suite.run(
            ["::methods"],
            f"""
my groups = {groups}
my weights = {weights.tolist()}
my raw = groups.group_contrast 0.95 weights
my all = groups.scheffe_contrast 0.95 weights
""",
            [
                ("raw.estimate", estimate),
                ("raw.stderr", se),
                ("raw.statistic", t),
                ("raw.p_value", 2 * stats.t.sf(abs(t), df)),
                ("raw.lower", estimate - t_width),
                ("raw.upper", estimate + t_width),
                ("all.statistic", f),
                ("all.p_value", stats.f.sf(f, k - 1, df)),
                ("all.lower", estimate - f_width),
                ("all.upper", estimate + f_width),
            ],
        )


def r_tukey(suite):
    # R reports second minus first. Reverse and negate each interval.
    refs = suite.r_values(
        [
            "local({m <- TukeyHSD(aov(weight ~ group, PlantGrowth))$group; c(-m[,1],-m[,3],-m[,2],m[,4])})"
        ]
    )
    values = suite.r_values(["PlantGrowth$weight"])
    groups = np.asarray(values).reshape(3, 10).tolist()
    suite.run(
        ["::comparisons"],
        f"my r = tukey_hsd 0.95 {groups}",
        [
            ("r.estimate", refs[:3]),
            ("r.lower", refs[3:6]),
            ("r.upper", refs[6:9]),
            ("r.p_value", refs[9:]),
        ],
        rtol=3e-6,
        atol=5e-8,
    )
