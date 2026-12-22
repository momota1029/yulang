"""Check continuous goodness of fit, plotting positions and both KS tails."""

import numpy as np
from scipy import stats


def ks_grid(suite):
    # Include the change of formula at 1/2, coincident cuts and very
    # small tails. Require relative agreement even below 1e-12.
    for n, ds in [
        (1, [0.01, 0.5, 0.75, 0.99, 1.0]),
        (2, [0.25, 0.3, 0.46, 0.5, 0.55, 0.6]),
        (3, [0.175, 0.33, 0.49999, 0.5, 0.501]),
        (5, [0.17, 0.22, 0.3, 0.4, 0.41, 0.43, 0.44, 0.5, 0.6]),
        (10, [0.1, 0.12, 0.2, 0.277, 0.3, 0.45, 0.5, 0.6999, 0.7, 0.99999]),
        (19, [0.05, 0.15, 0.19, 0.21, 0.4, 0.43, 0.497]),
        (34, [0.11, 0.2, 0.34, 0.49]),
        (64, [0.16]),
        (99, [0.115, 0.49]),
        (1000, [0.5, 0.99]),
    ]:
        cases = [(f"ks_finite_sf {n} {d}", stats.kstwo.sf(d, n)) for d in ds]
        suite.run(["::gof"], "", cases, atol=0)
    zs = [0.0, 0.09, 0.316, 0.4, 0.6, 0.81, 0.819999, 0.82, 0.83, 1.5, 3, 5, 11, 18]
    suite.run(["::gof"], "", [(f"kolmogorov_sf {z}", stats.kstwobign.sf(z)) for z in zs], atol=0)


def empirical(suite, use_r):
    rng = np.random.default_rng(334)
    for law, dist, sizes in [
        ("normal 0 1", stats.norm(), [1, 2, 5, 11, 28, 99, 100, 159]),
        ("student_t 4", stats.t(4), [4, 10, 31]),
        ("logistic_dist 0 2", stats.logistic(scale=2), [3, 11, 27]),
    ]:
        for n in sizes:
            values = rng.normal(size=n)
            if n == 11:
                values[1] = values[0]
            x = np.sort(values)
            a = 0.375 if n <= 10 else 0.5
            i = np.arange(1, n + 1)
            positions = (i - a) / (n + 1 - 2 * a)
            p = dist.cdf(x)
            d_up = np.max(i / n - p)
            d_down = np.max(p - (i - 1) / n)
            ties = np.any(np.diff(x) == 0)
            exact = n < 100 and not ties
            ks = stats.ks_1samp(x, dist.cdf, method="exact" if exact else "asymp")
            ad = -n - np.mean((2 * i - 1) * (dist.logcdf(x) + dist.logsf(x[::-1])))
            setup = f"""
my x = {values.tolist()}
my law = {law}
my pp = x.pp_plot law
my qq = x.qq_plot law
my d = x.cdf_distances law
my ks = x.ks_one_sample law
"""
            cases = [
                ("qq.sample", x),
                ("qq.probabilities", positions),
                ("qq.theoretical", dist.ppf(positions)),
                ("x.qq_normal.theoretical", stats.norm.ppf(positions)),
                ("pp.empirical", positions),
                ("pp.theoretical", p),
                ("pp.sample", x),
                ("d.kuiper", d_up + d_down),
                ("d.anderson_darling", ad),
                ("d.ks", ks.statistic),
                ("ks.plus", d_up),
                ("ks.minus", d_down),
                ("ks.statistic", ks.statistic),
                ("ks.p_value", ks.pvalue),
                ("ks.sign", ks.statistic_sign),
                ("ks.location", ks.statistic_location),
                ("if ks.ties: 1 else: 0", int(ties)),
                ("if ks.exact: 1 else: 0", int(exact)),
            ]
            if n >= 2:
                cases.append(("d.cramer_von_mises", stats.cramervonmises(x, dist.cdf).statistic))
            if use_r and law == "normal 0 1":
                raw = ",".join(map(str, values))
                ref = suite.r_values(
                    [f"suppressWarnings(ks.test(c({raw}), 'pnorm'))$p.value", f"ppoints({n})"]
                )
                cases += [("ks.p_value", ref[0]), ("qq.probabilities", ref[1:])]
            suite.run(["::methods", "::laws"], setup, cases)
