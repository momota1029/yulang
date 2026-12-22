"""Covariance regularization, partial correlations and Hotelling's T squared."""

import numpy as np
from scipy import stats


def shrinkage(suite):
    from sklearn.covariance import ledoit_wolf, oas, shrunk_covariance

    rng = np.random.default_rng(271)
    cases = [
        np.zeros((5, 2)),
        np.arange(6)[:, None],
        np.array([[0, 1], [1, 0], [0, -1], [-1, 0]]),
        rng.normal(size=(6, 9)),
        rng.normal(size=(30, 4)) * np.array([1, 2, 3, 5]),
        rng.normal(size=(8, 3)) * 1e-90,
        rng.normal(size=(8, 3)) * 1e90,
    ]
    for rows in cases:
        # The coefficient is invariant to global scaling. Evaluate the
        # references in moderate units to keep their fourth powers finite.
        scale = 1.0
        if np.abs(rows).max() > 1e80:
            scale = 1e90
        elif 0 < np.abs(rows).max() < 1e-80:
            scale = 1e-90
        centered = rows - rows.mean(axis=0)
        s = centered.T @ centered / len(rows)
        setup = f"""
my rows = {rows.tolist()}
my s = rows.empirical_covariance
my lw = rows.ledoit_wolf
my oracle = rows.oas
"""
        checks = [("s", s), ("s.shrunk_covariance 0.35", shrunk_covariance(s, 0.35))]
        for name, estimator in (("lw", ledoit_wolf), ("oracle", oas)):
            cov, w = estimator(rows / scale)
            checks += [
                (f"{name}.covariance", cov * scale * scale),
                (f"{name}.location", rows.mean(axis=0)),
                (f"{name}.shrinkage", w),
            ]
        suite.run(["::methods"], setup, checks, atol=0)


def correlations(suite):
    rng = np.random.default_rng(181)
    for n, p in [(6, 2), (15, 4), (12, 7)]:
        x = rng.normal(size=(n, p))
        x[:, 1] += x[:, 0]
        precision = np.linalg.inv(np.cov(x, rowvar=False))
        # Independent reference via least-squares residuals.
        partial = np.eye(p)
        for i in range(p):
            for j in range(i):
                design = np.column_stack((np.ones(n), np.delete(x, [i, j], axis=1)))
                targets = x[:, [i, j]]
                fitted = design @ np.linalg.lstsq(design, targets, rcond=None)[0]
                partial[i, j] = partial[j, i] = np.corrcoef(targets - fitted, rowvar=False)[0, 1]
        suite.run(
            ["::methods"],
            f"my rows = {x.tolist()}",
            [
                ("rows.precision_matrix", precision),
                ("rows.partial_correlations", partial),
                ("rows.covariance_matrix.cov_to_cor", np.corrcoef(x, rowvar=False)),
            ],
        )


def hotelling(suite):
    from statsmodels.stats.multivariate import test_mvmean, test_mvmean_2indep

    rng = np.random.default_rng(272)
    for n, p, m in [(6, 2, 5), (12, 5, 16), (20, 3, 24)]:
        x = rng.normal(size=(n, p))
        y = rng.normal(size=(n, p))
        z = rng.normal(size=(m, p))
        null = rng.normal(size=p)
        contrast = rng.normal(size=p)
        setup = f"""
my x = {x.tolist()}
my y = {y.tolist()}
my z = {z.tolist()}
my null = {null.tolist()}
my weights = {contrast.tolist()}
"""
        pooled = ((n - 1) * np.cov(x, rowvar=False) + (m - 1) * np.cov(z, rowvar=False)) / (
            n + m - 2
        )
        for expr, ref, mu, cov in (
            (
                "x.hotelling_test null",
                test_mvmean(x, null),
                x.mean(axis=0),
                np.cov(x, rowvar=False) / n,
            ),
            (
                "x.paired_hotelling y",
                test_mvmean(x - y),
                (x - y).mean(axis=0),
                np.cov(x - y, rowvar=False) / n,
            ),
            (
                "x.two_sample_hotelling z",
                test_mvmean_2indep(x, z),
                x.mean(axis=0) - z.mean(axis=0),
                pooled * (1 / n + 1 / m),
            ),
        ):
            q = stats.f.ppf(0.95, *ref.df) * ref.t2 / ref.statistic
            width = np.sqrt(q * np.diag(cov))
            delta = np.sqrt(q * contrast @ cov @ contrast)
            program = (
                setup
                + f"""
my fit = {expr}
my region = fit.hotelling_region 0.95
my direction = fit.hotelling_contrast 0.95 weights
"""
            )
            suite.run(
                ["::methods"],
                program,
                [
                    ("fit.estimate", mu),
                    ("fit.covariance", cov),
                    ("fit.t_squared", ref.t2),
                    ("fit.statistic", ref.statistic),
                    ("fit.p_value", ref.pvalue),
                    ("[fit.df1,fit.df2]", ref.df),
                    ("region.critical", q),
                    ("region.lower", mu - width),
                    ("region.upper", mu + width),
                    ("direction.estimate", mu @ contrast),
                    ("direction.lower", mu @ contrast - delta),
                    ("direction.upper", mu @ contrast + delta),
                ],
            )
